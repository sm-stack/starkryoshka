//! Multiproof layout shared by binary and quaternary resident trees.
use crate::Result;

pub fn offsets(mut leaves: u64, arity: u64, ids: &[u64]) -> Result<Vec<u64>> {
    if ids.is_empty() || ids[ids.len() - 1] >= leaves || ids.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid opening indices".into());
    }
    let mut active = ids.to_vec();
    let mut base = 0;
    let mut out = Vec::new();
    while leaves > 1 {
        let mut parents = Vec::new();
        for group in active.chunk_by(|a, b| a / arity == b / arity) {
            let parent = group[0] / arity;
            parents.push(parent);
            for i in parent * arity..(parent + 1) * arity {
                if !group.contains(&i) {
                    out.push(base + i);
                }
            }
        }
        active = parents;
        base += leaves;
        leaves /= arity;
    }
    Ok(out)
}

#[test]
fn ordered_siblings_skip_known_children() {
    assert_eq!(
        offsets(16, 4, &[1, 2, 12]).unwrap(),
        [0, 3, 13, 14, 15, 17, 18]
    );
    assert_eq!(offsets(8, 2, &[0, 1, 5]).unwrap(), [4, 9, 11]);
    for ids in [&[1, 1][..], &[3, 2], &[0, 8], &[]] {
        assert!(offsets(8, 2, ids).is_err());
    }
}
