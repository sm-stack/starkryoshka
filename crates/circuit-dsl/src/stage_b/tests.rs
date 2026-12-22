use super::*;
use starkryoshka_whir::WrapMode;

pub(super) fn schedule(mode: WrapMode, fast: bool) -> WhirParams<'static> {
    let zk = mode == WrapMode::Zk;
    let mut p = WhirParams {
        log_degree: 16,
        log_inv_rate: if zk { 12 } else { 11 },
        folding_factors: &[5, 4],
        domain_shrink: &[1, 1],
        num_queries: if zk { &[18, 14] } else { &[20, 15] },
        grinding_bits_queries: &[26, 24],
        num_ood_samples: &[1],
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: mode,
        frontier_depth: 0,
        min_zk_blinding_dof: if zk { 2265 } else { 1993 },
    };
    if fast {
        p.log_inv_rate -= 8;
        p.num_queries = &[4, 3];
        p.grinding_bits_queries = &[8, 8];
    }
    p
}

#[test]
fn production_counts() {
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        let program = Program {
            params: schedule(mode, false),
            fast: false,
            public: [Fp::ZERO; 8],
        };
        let c = program.counts();
        std::println!("{mode:?} {c:?}");
        assert!(c.is_ok());
    }
}
