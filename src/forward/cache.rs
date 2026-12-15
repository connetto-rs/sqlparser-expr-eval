use alloc::{collections::BTreeMap, vec::Vec};
use core::fmt::Debug;

use crate::{Evaluation, Guarantees, Volatility};

#[derive(Clone, Copy, Default)]
pub(super) struct Scope {
    pub(super) deepest: u32,
    pub(super) chain: bool,
}

pub(super) struct Reading<Reference, Handle> {
    pub(super) guarantees: Guarantees<Reference, Handle>,
    pub(super) evaluation: Evaluation<Handle>,
    pub(super) budget: u32,
    pub(super) spent: u32,
    pub(super) depth: u32,
    pub(super) chain: bool,
    pub(super) collected: bool,
    pub(super) volatility: Volatility,
}

pub(crate) struct ReadCache<Reference, Handle> {
    entries: Option<BTreeMap<usize, Vec<Reading<Reference, Handle>>>>,
}

impl<Reference, Handle> Default for ReadCache<Reference, Handle> {
    fn default() -> Self {
        Self { entries: None }
    }
}

impl<Reference: Clone + Ord, Handle: Clone + Ord + Debug> ReadCache<Reference, Handle> {
    pub(super) fn enable(&mut self) {
        self.entries.get_or_insert_with(BTreeMap::new);
    }

    pub(super) fn get(
        &self,
        address: usize,
        guarantees: &Guarantees<Reference, Handle>,
        budget: u32,
        depth: u32,
        collecting: bool,
    ) -> Option<&Reading<Reference, Handle>> {
        self.entries.as_ref()?.get(&address)?.iter().find(|reading| {
            (!collecting || reading.collected)
                && (!reading.chain || reading.budget == budget)
                && depth.saturating_add(reading.depth) < super::DEPTH_LIMIT
                && &reading.guarantees == guarantees
        })
    }

    pub(super) fn enabled(&self) -> bool {
        self.entries.is_some()
    }

    pub(super) fn insert(&mut self, address: usize, reading: Reading<Reference, Handle>) {
        if let Some(entries) = &mut self.entries {
            entries.entry(address).or_default().push(reading);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Raises;

    #[test]
    fn cache_keys_include_guarantees_budget_depth_and_collection() {
        let mut cache = ReadCache::<String, String>::default();
        cache.enable();
        cache.insert(
            1,
            Reading {
                guarantees: Guarantees::new(),
                evaluation: Evaluation::unknown(None),
                budget: 8,
                spent: 2,
                depth: 3,
                chain: true,
                collected: false,
                volatility: Volatility::Immutable,
            },
        );
        assert!(cache.get(1, &Guarantees::new(), 8, 0, false).is_some());
        assert!(cache.get(1, &Guarantees::impossible(), 8, 0, false).is_none());
        assert!(cache.get(1, &Guarantees::new(), 7, 0, false).is_none());
        assert!(
            cache.get(1, &Guarantees::new(), 8, super::super::DEPTH_LIMIT - 3, false).is_none()
        );
        assert!(cache.get(1, &Guarantees::new(), 8, 0, true).is_none());
        assert!(cache.get(2, &Guarantees::new(), 8, 0, false).is_none());
    }

    #[test]
    fn budget_independent_readings_reuse_collected_facts() {
        let mut cache = ReadCache::<String, String>::default();
        cache.enable();
        cache.insert(
            1,
            Reading {
                guarantees: Guarantees::new(),
                evaluation: Evaluation::unknown(None),
                budget: 0,
                spent: 0,
                depth: 0,
                chain: false,
                collected: true,
                volatility: Volatility::Stable,
            },
        );
        assert!(cache.get(1, &Guarantees::new(), 64, 0, true).is_some());
        assert!(cache.get(1, &Guarantees::new(), 64, 0, false).is_some());
    }

    #[test]
    fn disabled_cache_does_not_retain_readings() {
        let mut cache = ReadCache::<String, String>::default();
        cache.insert(
            1,
            Reading {
                guarantees: Guarantees::new(),
                evaluation: Evaluation::condition(crate::Outcomes::TRUE, Raises::Never),
                budget: 0,
                spent: 0,
                depth: 0,
                chain: false,
                collected: true,
                volatility: Volatility::Immutable,
            },
        );
        cache.enable();
        assert!(cache.get(1, &Guarantees::new(), 0, 0, true).is_none());
    }
}
