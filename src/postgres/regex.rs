//! The subset of PostgreSQL's advanced regular expressions whose compilation
//! and matching the evaluator decides.
//!
//! A pattern of the subset holds literal characters, `\` before an ASCII
//! punctuation character, `.`, bracket expressions of characters and
//! ranges, `^`, `$`, capturing and `(?:` groups, alternation, and the
//! quantifiers `*`, `+`, `?` and `{m}`, `{m,}`, `{m,n}`, greedy or not. It
//! holds no back reference, lookaround, class, escape letter, director or
//! embedded option, so `textregexeq` matches it through the search DFA alone
//! and runs no recursion that may outgrow the stack. A pattern outside the
//! subset stays unknown.

use alloc::{boxed::Box, vec, vec::Vec};
use core::str::Chars;

use sql_values::postgres::{BuiltinType, PgValue};

use crate::{
    Context, Type,
    domain::{Evaluation, Outcomes, Values},
    scalar::{ScalarType, TextRules},
};

const DUPMAX: usize = 255;

const GROUP_DEPTH_LIMIT: usize = 64;

const EXPANDED_SIZE_LIMIT: usize = 10_000;

/// The result of `subject ~ pattern`, or of `subject !~ pattern` when
/// `negated`, `None` where it stays unknown.
///
/// `textregexeq` and `textregexne` are strict, so a `NULL` operand answers
/// `NULL` without compiling the pattern. Otherwise the match raises where
/// the pattern does not compile, where the operands resolve to no collation
/// or to a nondeterministic one, and where an execution limit is reached.
/// A pattern of the subset compiles and is small enough that the only
/// limits left are on memory, which the evaluator does not count as raising
/// anywhere else either.
pub(super) fn regex_match<C: Context>(
    subject: &Evaluation<C::Type>,
    negated: bool,
    pattern: &Evaluation<C::Type>,
    context: &C,
) -> Option<Evaluation<C::Type>> {
    let text = |operand: &Evaluation<C::Type>| {
        matches!(operand.scalar(context), ScalarType::Text(_) | ScalarType::UnknownLiteral)
    };
    if !text(subject) || !text(pattern) {
        return None;
    }
    if subject.is_impossible() || pattern.is_impossible() {
        return Some(Evaluation::impossible(Type::Builtin(BuiltinType::Boolean)));
    }
    let error = subject.may_raise() || pattern.may_raise();
    if subject.is_always_null() || pattern.is_always_null() {
        return Some(Evaluation::null(Type::Builtin(BuiltinType::Boolean)).with_error(error));
    }
    TextRules::resolved(subject.collation(), pattern.collation())
        .filter(|rules| rules.identity_equality)?;
    let Values::Listed(patterns) = pattern.values() else {
        return None;
    };
    let patterns = patterns
        .iter()
        .map(|pattern| {
            match pattern {
                PgValue::Text(pattern) => Regex::new(pattern),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let mut outcomes = Outcomes {
        truth: false,
        falsity: false,
        null: subject.may_be_null() || pattern.may_be_null(),
    };
    match subject.values() {
        Values::Listed(subjects) => {
            for subject in subjects {
                let PgValue::Text(subject) = subject else {
                    return None;
                };
                for regex in &patterns {
                    if regex.is_match(subject) == negated {
                        outcomes.falsity = true;
                    } else {
                        outcomes.truth = true;
                    }
                }
            }
        }
        Values::Unlisted(_) => {
            outcomes.truth = true;
            outcomes.falsity = true;
        }
    }
    Some(Evaluation::condition(outcomes, error))
}

/// A parsed pattern of the subset.
#[derive(Debug)]
enum Node {
    Char(char),
    Any,
    /// The bracket expression at this index of the parser's sets.
    Set(usize),
    Start,
    End,
    Concat(Vec<Node>),
    Alternation(Vec<Node>),
    Repeat {
        node: Box<Node>,
        min: usize,
        max: Option<usize>,
    },
}

impl Node {
    /// The size of the pattern with its bounded repetitions copied out, as
    /// PostgreSQL's compiler copies them.
    fn expanded_size(&self, sets: &[Set]) -> usize {
        match self {
            Self::Char(_) | Self::Any | Self::Start | Self::End => 1,
            Self::Set(index) => 1 + sets[*index].ranges.len(),
            Self::Concat(nodes) | Self::Alternation(nodes) => {
                nodes.iter().fold(1, |size, node| size.saturating_add(node.expanded_size(sets)))
            }
            Self::Repeat { node, min, max } => {
                node.expanded_size(sets).saturating_mul(max.unwrap_or(*min) + 1)
            }
        }
    }
}

/// A bracket expression.
#[derive(Debug)]
struct Set {
    negated: bool,
    ranges: Vec<(char, char)>,
}

impl Set {
    fn contains(&self, character: char) -> bool {
        self.ranges.iter().any(|(low, high)| (*low..=*high).contains(&character)) != self.negated
    }
}

struct Parser<'pattern> {
    chars: Chars<'pattern>,
    depth: usize,
    sets: Vec<Set>,
}

impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.clone().next()
    }

    fn eat(&mut self, expected: char) -> bool {
        let eaten = self.peek() == Some(expected);
        if eaten {
            self.chars.next();
        }
        eaten
    }

    fn alternation(&mut self) -> Option<Node> {
        let mut branches = vec![self.branch()?];
        while self.eat('|') {
            branches.push(self.branch()?);
        }
        Some(if branches.len() == 1 { branches.pop()? } else { Node::Alternation(branches) })
    }

    fn branch(&mut self) -> Option<Node> {
        let mut pieces = Vec::new();
        while let Some(next) = self.peek() {
            if next == '|' || next == ')' {
                break;
            }
            pieces.push(self.piece()?);
        }
        Some(Node::Concat(pieces))
    }

    fn piece(&mut self) -> Option<Node> {
        let atom = self.atom()?;
        if !matches!(self.peek(), Some('*' | '+' | '?' | '{')) {
            return Some(atom);
        }
        // PostgreSQL refuses a quantified anchor.
        if matches!(atom, Node::Start | Node::End) {
            return None;
        }
        let (min, max) = match self.chars.next()? {
            '*' => (0, None),
            '+' => (1, None),
            '?' => (0, Some(1)),
            _ => self.bound()?,
        };
        // Greediness decides which match is reported, never whether one is.
        self.eat('?');
        // PostgreSQL refuses a quantifier on a quantified atom.
        if matches!(self.peek(), Some('*' | '+' | '?' | '{')) {
            return None;
        }
        Some(Node::Repeat { node: Box::new(atom), min, max })
    }

    fn atom(&mut self) -> Option<Node> {
        match self.chars.next()? {
            '(' => {
                if self.eat('?') && !self.eat(':') {
                    return None;
                }
                if self.depth == GROUP_DEPTH_LIMIT {
                    return None;
                }
                self.depth += 1;
                let group = self.alternation()?;
                self.depth -= 1;
                self.eat(')').then_some(group)
            }
            '.' => Some(Node::Any),
            '^' => Some(Node::Start),
            '$' => Some(Node::End),
            '[' => self.set(),
            '\\' => self.chars.next().filter(char::is_ascii_punctuation).map(Node::Char),
            ')' | '|' | '*' | '+' | '?' | '{' | '}' | ']' => None,
            literal => Some(Node::Char(literal)),
        }
    }

    /// The bracket expression after its `[`.
    fn set(&mut self) -> Option<Node> {
        let negated = self.eat('^');
        let mut ranges = Vec::new();
        if self.eat('-') {
            ranges.push(('-', '-'));
        }
        loop {
            let low = match self.chars.next()? {
                ']' if !ranges.is_empty() => break,
                '-' if self.eat(']') => {
                    ranges.push(('-', '-'));
                    break;
                }
                '[' | '\\' | ']' | '-' => return None,
                low => low,
            };
            let mut ahead = self.chars.clone();
            if ahead.next() == Some('-') && ahead.next().is_some_and(|next| next != ']') {
                self.chars.next();
                let high = self.chars.next()?;
                if matches!(high, '[' | '\\' | ']' | '-') || high < low {
                    return None;
                }
                ranges.push((low, high));
            } else {
                ranges.push((low, low));
            }
        }
        self.sets.push(Set { negated, ranges });
        Some(Node::Set(self.sets.len() - 1))
    }

    /// The bounds of a `{m}`, `{m,}` or `{m,n}` quantifier after its `{`.
    fn bound(&mut self) -> Option<(usize, Option<usize>)> {
        let min = self.count()?;
        let max = if self.eat(',') {
            if self.peek() == Some('}') { None } else { Some(self.count()?) }
        } else {
            Some(min)
        };
        if !self.eat('}') || max.is_some_and(|max| max < min) {
            return None;
        }
        Some((min, max))
    }

    fn count(&mut self) -> Option<usize> {
        let mut count: Option<usize> = None;
        while let Some(digit) = self.peek().and_then(|next| next.to_digit(10)) {
            self.chars.next();
            let value = count.unwrap_or(0) * 10 + usize::try_from(digit).ok()?;
            if value > DUPMAX {
                return None;
            }
            count = Some(value);
        }
        count
    }
}

/// A step of the matching automaton.
#[derive(Debug, Clone, Copy)]
enum Step {
    Char(char),
    Any,
    Set(usize),
    Start,
    End,
    Split(usize, usize),
    Jump(usize),
    Match,
}

/// A pattern of the subset compiled to an automaton that decides whether a
/// text holds a match.
#[derive(Debug)]
pub(super) struct Regex {
    steps: Vec<Step>,
    sets: Vec<Set>,
}

impl Regex {
    /// The compiled `pattern`, `None` when it falls outside the subset.
    pub(super) fn new(pattern: &str) -> Option<Self> {
        let mut parser = Parser { chars: pattern.chars(), depth: 0, sets: Vec::new() };
        let node = parser.alternation()?;
        if parser.chars.next().is_some() || node.expanded_size(&parser.sets) > EXPANDED_SIZE_LIMIT {
            return None;
        }
        let mut regex = Self { steps: Vec::new(), sets: parser.sets };
        regex.compile(&node);
        regex.steps.push(Step::Match);
        Some(regex)
    }

    fn compile(&mut self, node: &Node) {
        match node {
            Node::Char(character) => self.steps.push(Step::Char(*character)),
            Node::Any => self.steps.push(Step::Any),
            Node::Set(index) => self.steps.push(Step::Set(*index)),
            Node::Start => self.steps.push(Step::Start),
            Node::End => self.steps.push(Step::End),
            Node::Concat(nodes) => {
                for node in nodes {
                    self.compile(node);
                }
            }
            Node::Alternation(branches) => {
                let mut exits = Vec::with_capacity(branches.len());
                for (position, branch) in branches.iter().enumerate() {
                    if position + 1 == branches.len() {
                        self.compile(branch);
                        break;
                    }
                    let split = self.steps.len();
                    self.steps.push(Step::Split(split + 1, 0));
                    self.compile(branch);
                    exits.push(self.steps.len());
                    self.steps.push(Step::Jump(0));
                    self.steps[split] = Step::Split(split + 1, self.steps.len());
                }
                let end = self.steps.len();
                for exit in exits {
                    self.steps[exit] = Step::Jump(end);
                }
            }
            Node::Repeat { node, min, max } => {
                for _ in 0..*min {
                    self.compile(node);
                }
                if let Some(max) = max {
                    let mut exits = Vec::with_capacity(max - min);
                    for _ in *min..*max {
                        exits.push(self.steps.len());
                        self.steps.push(Step::Split(self.steps.len() + 1, 0));
                        self.compile(node);
                    }
                    let end = self.steps.len();
                    for exit in exits {
                        self.steps[exit] = Step::Split(exit + 1, end);
                    }
                } else {
                    let split = self.steps.len();
                    self.steps.push(Step::Split(split + 1, 0));
                    self.compile(node);
                    self.steps.push(Step::Jump(split));
                    self.steps[split] = Step::Split(split + 1, self.steps.len());
                }
            }
        }
    }

    /// Whether `subject` holds a match anywhere, `^` and `$` anchoring at
    /// its ends alone and `.` and a negated bracket expression matching a
    /// newline, as PostgreSQL's matching without flags does.
    pub(super) fn is_match(&self, subject: &str) -> bool {
        // The position each step was last reached at, to visit it once per
        // position.
        let mut reached = vec![usize::MAX; self.steps.len()];
        let mut consuming = Vec::new();
        let mut seeds = Vec::new();
        let mut pending = Vec::new();
        let mut characters = subject.chars();
        let mut position = 0;
        loop {
            let character = characters.next();
            consuming.clear();
            pending.append(&mut seeds);
            // A match may start at every position.
            pending.push(0);
            while let Some(index) = pending.pop() {
                if reached[index] == position {
                    continue;
                }
                reached[index] = position;
                match self.steps[index] {
                    Step::Match => return true,
                    Step::Split(first, second) => pending.extend([second, first]),
                    Step::Jump(target) => pending.push(target),
                    Step::Start if position == 0 => pending.push(index + 1),
                    Step::End if character.is_none() => pending.push(index + 1),
                    Step::Start | Step::End => {}
                    Step::Char(_) | Step::Any | Step::Set(_) => consuming.push(index),
                }
            }
            let Some(character) = character else {
                return false;
            };
            for &index in &consuming {
                let consumed = match self.steps[index] {
                    Step::Char(expected) => expected == character,
                    Step::Set(set) => self.sets[set].contains(character),
                    _ => true,
                };
                if consumed {
                    seeds.push(index + 1);
                }
            }
            position += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::{collections::BTreeSet, string::String};

    use sql_values::postgres::{BuiltinType, PgValue};

    use super::{Regex, regex_match};
    use crate::{
        Type,
        domain::{Evaluation, Values},
        test_context::ColumnContext,
    };

    /// An evaluation of `ty` that is never `NULL`, never raises and takes
    /// `values` alone.
    fn listed(ty: BuiltinType, values: impl IntoIterator<Item = PgValue>) -> Evaluation {
        Evaluation::new(
            Type::Builtin(ty),
            false,
            false,
            Values::Listed(values.into_iter().collect::<BTreeSet<_>>()),
        )
    }

    #[test]
    fn an_impossible_operand_makes_the_match_impossible() {
        let never = Evaluation::impossible(Type::Builtin(BuiltinType::Text));
        let pattern = listed(BuiltinType::Text, [PgValue::Text(String::from("a"))]);
        let evaluation = regex_match(&never, false, &pattern, &ColumnContext::new())
            .expect("both operands are text");
        assert!(evaluation.is_impossible());
    }

    /// An untyped operand may list a value that is not text, which the
    /// match leaves unknown.
    #[test]
    fn a_listed_value_that_is_not_text_stays_unknown() {
        let text = listed(BuiltinType::Text, [PgValue::Text(String::from("a"))]);
        let number = listed(BuiltinType::Unknown, [PgValue::Integer(1)]);
        let context = ColumnContext::new();
        assert!(regex_match(&number, false, &text, &context).is_none());
        assert!(regex_match(&text, false, &number, &context).is_none());
    }

    /// Patterns PostgreSQL 18 compiles, with texts and whether each matches,
    /// as `SELECT text ~ pattern` answers.
    #[test]
    fn matches_as_postgresql_does() {
        for (pattern, text, expected) in [
            ("", "x", true),
            ("()", "x", true),
            ("a|", "x", true),
            ("|a", "x", true),
            ("[a^]", "^", true),
            ("a$", "a\n", false),
            ("^.$", "\n", true),
            ("^[^a]$", "\n", true),
            ("a^b", "ab", false),
            ("^a{0}b$", "b", true),
            ("^ab?c$", "ac", true),
            ("^ab?c$", "abbc", false),
            ("^a{1,2}?a$", "aaa", true),
            ("[-a]", "-", true),
            ("[a-]", "-", true),
            ("a\\.", "a.", true),
            ("a\\.", "ab", false),
            ("^[a-z]$", "é", false),
            ("^[à-ÿ]$", "é", true),
            ("a{255}", "a", false),
            ("^(ab|cd)*$", "abcdab", true),
            ("^(ab|cd)*$", "abc", false),
            ("^(a*)*$", "aaa", true),
            ("^(?:a|b)+c$", "abbac", true),
            ("b{2,}", "abbbc", true),
            ("b{2,}", "abc", false),
            ("^x{2,3}$", "xxxx", false),
            (
                "^[a-z_][a-z0-9_]*:(read|insert|update|delete)(,[a-z_][a-z0-9_]*:(read|insert|update|delete))*$",
                "resources:read,team_members:delete",
                true,
            ),
            (
                "^[a-z_][a-z0-9_]*:(read|insert|update|delete)(,[a-z_][a-z0-9_]*:(read|insert|update|delete))*$",
                "resources:read,",
                false,
            ),
        ] {
            let regex = Regex::new(pattern).unwrap_or_else(|| panic!("{pattern} is in the subset"));
            assert_eq!(regex.is_match(text), expected, "{text:?} ~ {pattern:?}");
        }
    }

    /// Patterns PostgreSQL refuses, and patterns it compiles that hold
    /// what the subset leaves out, all outside the subset.
    #[test]
    fn leaves_out_what_it_does_not_decide() {
        let deep = format!("{}a{}", "(".repeat(65), ")".repeat(65));
        for pattern in [
            "[z-a]",
            "a**",
            "a{256}",
            "*a",
            "^*a",
            "a{3,2}",
            "(a",
            "a)",
            "a\\",
            "[a",
            "[]a]",
            "[a-c-e]",
            "(a)\\1",
            "(?=a)",
            "(?i)a",
            "***=a",
            "\\d",
            "[[:alpha:]]",
            "[\\d]",
            "a{",
            "a}",
            "((a{100}){100}){100}",
            deep.as_str(),
        ] {
            assert!(Regex::new(pattern).is_none(), "{pattern}");
        }
    }
}
