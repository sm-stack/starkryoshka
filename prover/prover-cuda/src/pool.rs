//! Exact-size device leases. Two idle bridge codewords and their trees
//! share the same 4 GiB ceiling as scratch. A pair of 2 GiB n26 releases
//! must not flush them, nor can a 512 MiB n26 input borrow a codeword.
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
