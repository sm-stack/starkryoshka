//! Exact-size device leases. Two idle bridge codewords and their trees
//! share the same 4 GiB ceiling as scratch. A pair of 2 GiB n26 releases
//! must not flush them, nor can a 512 MiB n26 input borrow a codeword.
use crate::Result;

const LIMIT: usize = 1 << 29; // u64 words

struct Entry<T> {
    value: T,
    words: usize,
    bridge: bool,
}
pub(crate) struct Idle<T> {
    entries: Vec<Entry<T>>,
    words: usize,
}
impl<T> Default for Idle<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            words: 0,
        }
    }
}
impl<T> Idle<T> {
    pub fn words(&self) -> usize {
        self.words
    }
    fn remove(&mut self, i: usize) -> T {
        let e = self.entries.remove(i);
        self.words -= e.words;
        e.value
    }
    pub fn take(&mut self, words: usize, bridge: bool) -> Option<T> {
        let i = self
            .entries
            .iter()
            .position(|e| e.words == words && e.bridge == bridge)?;
        Some(self.remove(i))
    }
    pub fn put(&mut self, value: T, words: usize, bridge: bool) {
        if words > LIMIT {
            return;
        }
        if bridge
            && self
                .entries
                .iter()
                .filter(|e| e.bridge && e.words == words)
                .count()
                >= 2
        {
            return;
        }
        self.entries.push(Entry {
            value,
            words,
            bridge,
        });
        self.words += words;
        while self.words > LIMIT {
            let i = self.entries.iter().position(|e| !e.bridge).unwrap_or(0);
            self.remove(i);
        }
    }
}
/// Repeat `attempt` until it succeeds or `trim` has nothing left to release.
/// Other lanes return leases while `trim` waits for the device, so a single
/// retry could fail with memory still reclaimable.
pub(crate) fn reclaiming<T>(
    mut attempt: impl FnMut() -> Result<Option<T>>,
    mut trim: impl FnMut() -> Result<bool>,
) -> Result<Option<T>> {
    let mut trimmed = false;
    loop {
        if let Some(value) = attempt()? {
            return Ok(Some(value));
        }
        // The first trim can free driver blocks without finding a lease.
        if !trim()? && trimmed {
            // Memory outside the pool can come back during the last trim.
            return attempt();
        }
        trimmed = true;
    }
}

#[test]
fn reclaiming_continues_while_lanes_return_leases() -> Result<()> {
    // Words freed by each trim, whether it reports a lease, and whether three
    // words ever fit.
    for (released, fits) in [
        (vec![(3, true)], true),
        (vec![(0, false), (1, true), (2, true)], true),
        (vec![(1, true), (1, true), (1, true)], true),
        (vec![(0, false), (3, false)], true),
        (vec![(0, false), (0, false)], false),
        (vec![(2, true), (0, false)], false),
    ] {
        let free = std::cell::Cell::new(0);
        let mut trims = released.iter();
        let found = reclaiming(
            || Ok((free.get() >= 3).then_some(())),
            || {
                let (words, lease) = trims.next().ok_or("trimmed after giving up")?;
                free.set(free.get() + words);
                Ok(*lease)
            },
        )?;
        assert_eq!(found.is_some(), fits, "{released:?}");
        assert!(trims.next().is_none());
    }
    Ok(())
}

#[test]
fn bridge_survives_n25_n26_and_n20_churn() {
    let mut cache = Idle::default();
    let code = 1 << 26;
    let nodes = (4 * (1 << 22) - 1) / 3 * 4;
    for i in 0..2 {
        cache.put(i, code, true);
        cache.put(i, nodes, true);
    }
    for input in [1 << 25, 1 << 26].repeat(2) {
        assert!(cache.take(code, false).is_none());
        for words in [
            input,
            1 << 28,
            (4 * (1 << 24) - 1) / 3 * 4,
            1 << 28,
            1 << 20,
        ] {
            cache.put(99, words, false);
            assert!(cache.words() <= LIMIT);
        }
    }
    for i in 0..2 {
        assert_eq!(cache.take(code, true), Some(i));
        assert_eq!(cache.take(nodes, true), Some(i));
    }
}
