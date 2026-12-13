//! The lengths of the strings a `LIKE` or `GLOB` pattern matches.

use core::ops::Bound;

use crate::domain::Interval;

/// The one character `escape` spells, `None` for any other length.
pub(crate) fn one_character(escape: &str) -> Option<char> {
    let mut characters = escape.chars();
    let character = characters.next()?;
    characters.next().is_none().then_some(character)
}

/// The lengths of the strings the `LIKE` pattern `pattern` matches, `escape`
/// making the character after it literal. `None` when the pattern ends with
/// its escape or holds an unescaped character of `refused`, which some
/// dialect reads otherwise.
pub(crate) fn like_lengths(
    pattern: &str,
    escape: Option<char>,
    refused: &[char],
) -> Option<Interval<u64>> {
    let mut characters = pattern.chars();
    let mut fixed = 0;
    let mut open = false;
    while let Some(character) = characters.next() {
        if Some(character) == escape {
            characters.next()?;
        } else if character == '%' {
            open = true;
            continue;
        } else if refused.contains(&character) {
            return None;
        }
        fixed += 1;
    }
    Some(lengths(fixed, open))
}

/// The lengths of the strings the SQLite `GLOB` pattern `pattern` matches,
/// `None` when one of its bracket expressions does not close.
pub(crate) fn glob_lengths(pattern: &str) -> Option<Interval<u64>> {
    let mut characters = pattern.chars();
    let mut fixed = 0;
    let mut open = false;
    while let Some(character) = characters.next() {
        match character {
            '*' => {
                open = true;
                continue;
            }
            '[' => {
                // The first member of a set, `]` included, never closes it.
                if characters.next()? == '^' {
                    characters.next()?;
                }
                characters.find(|&member| member == ']')?;
            }
            _ => {}
        }
        fixed += 1;
    }
    Some(lengths(fixed, open))
}

/// `fixed` characters and, when `open`, any number more.
fn lengths(fixed: u64, open: bool) -> Interval<u64> {
    Interval {
        low: Bound::Included(fixed),
        high: if open { Bound::Unbounded } else { Bound::Included(fixed) },
    }
}

#[cfg(test)]
mod tests {
    use core::ops::Bound;

    use super::{glob_lengths, like_lengths};
    use crate::domain::Interval;

    fn between(low: u64, high: Option<u64>) -> Interval<u64> {
        Interval { low: Bound::Included(low), high: high.map_or(Bound::Unbounded, Bound::Included) }
    }

    #[test]
    fn like_counts_each_character_and_opens_on_a_percent() {
        for (pattern, escape, refused, expected) in [
            ("____-__-__", None, &['\\', '['][..], Some(between(10, Some(10)))),
            ("ab%", None, &['\\', '['], Some(between(2, None))),
            ("a#%b", Some('#'), &['['], Some(between(3, Some(3)))),
            ("été", None, &['\\', '['], Some(between(3, Some(3)))),
            ("", None, &['\\', '['], Some(between(0, Some(0)))),
            (r"a\_b", None, &['\\', '['], None),
            ("[0-9]", None, &['\\', '['], None),
            (r"a\_b", Some('\\'), &[], Some(between(3, Some(3)))),
            ("[0-9]", Some('\\'), &[], Some(between(5, Some(5)))),
            ("a#[b", Some('#'), &['['], Some(between(3, Some(3)))),
            ("ab#", Some('#'), &[], None),
        ] {
            assert_eq!(like_lengths(pattern, escape, refused), expected, "{pattern}");
        }
    }

    #[test]
    fn glob_counts_a_bracket_expression_as_one_character() {
        for (pattern, expected) in [
            ("[0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]", Some(between(10, Some(10)))),
            ("[^]a]??", Some(between(3, Some(3)))),
            ("ab*", Some(between(2, None))),
            ("[0-9", None),
            ("*", Some(between(0, None))),
            ("[]]", Some(between(1, Some(1)))),
        ] {
            assert_eq!(glob_lengths(pattern), expected, "{pattern}");
        }
    }
}
