extern crate std;
use super::{build::Parameters, *};
use crate::{
    leanvm::{NODE, RANGE, SOURCE, WIRE},
    proof::{Result, RvmError, late::Prover},
};
use alloc::vec;
use starkryoshka_field::Fp;
use starkryoshka_leanpcs::{self as pcs, Duplex, E, HashSuite, K, Poseidon2, witness};
use starkryoshka_leanvm_verifier::{
    pcs::{Transcript, verify_config},
    sponge::{OuterDigest, Sponge},
};
use starkryoshka_membership::{VerifyingKey, statement::Statement, v5z::claims};

// Sizing only. Exercise the actual verifier loops without allocating 2^28
// client words. Record all duplex operations but supply zero test draws,
// zero leaves and zero roots. Every scalar still has its own source ID.
// The recorder then replaces sources with dense words and expands paths.
#[derive(Clone)]
struct Sizing(Sponge);
impl Duplex for Sizing {
    type Root = OuterDigest;
    type Bytes = [u8; 32];
    const ROOT_BYTES: usize = 32;
    fn encode(d: OuterDigest) -> [u8; 32] {
        Sponge::encode(d)
    }
    fn decode(bytes: &[u8]) -> Option<OuterDigest> {
        Sponge::decode(bytes)
    }
    fn outer(d: OuterDigest) -> Option<OuterDigest> {
        Some(d)
    }
    fn leaf(_: &[K]) -> OuterDigest {
        [Fp::ZERO; 4]
    }
    fn pair(_: OuterDigest, _: OuterDigest) -> OuterDigest {
        [Fp::ZERO; 4]
    }
    fn observe(&mut self, x: E) {
        self.0.observe(x);
    }
    fn observe_root(&mut self, d: OuterDigest) {
        self.0.observe_root(d);
    }
    fn sample(&mut self) -> E {
        let _ = self.0.sample();
        E::ZERO
    }
    fn absorb_nonce(&mut self, x: E) -> u64 {
        let _ = self.0.absorb_nonce(x);
        0
    }
}

fn sizing<const LIGHT: bool>(log_rows: usize, depth: usize) -> Result<Execution> {
    let vk = VerifyingKey::<Poseidon2<LIGHT>> {
        log_rows,
        depth,
        root: [Fp::ZERO; 4],
    };
    let public = Statement {
        msg: [0; 40],
        piop: [0; 32],
    };
    let w = witness::generate_leanpcs(true, || {
        let stream = [0; 2 * 32 + 5 * 24];
        let proof = vec![0; 1 << 16];
        for c in claims(&vk, &public, &stream).map_err(|_| pcs::PcsError::WhirShape)? {
            let config = pcs::schedule::<Poseidon2<LIGHT>>(c.n())?;
            let mut t = Transcript::seeded(&proof, Sizing(Poseidon2::<LIGHT>::claim_seed(&c)?));
            verify_config(
                &mut t,
                c.n(),
                64,
                c.value,
                c.root,
                &|x| pcs::eq_eval(x, &c.point),
                &config,
            )?;
        }
        Ok(())
    })
    .map_err(|_| RvmError::Relation)?;
    Ok(Execution {
        w,
        pvh: public.pvh(),
        app: Parameters {
            air: LeanPcsMembership(Poseidon2::<LIGHT>::PROFILE),
            log_rows,
            root: vk.root,
            public,
        },
    })
}
fn measure(exec: &Execution) -> Result<[usize; 7]> {
    let base = exec.base()?;
    let n = base.rows;
    let h = base.columns[0].len() / 64;
    let count = |op: usize| {
        base.columns[0][op * h..][..n]
            .iter()
            .filter(|&&v| v == Fp::ONE)
            .count()
    };
    let nodes = |width| {
        exec.w
            .cells
            .iter()
            .filter(|c| c.width == width && c.carries.is_some())
            .count()
    };
    let (e, k) = (nodes(3), nodes(1));
    assert_eq!(count(NODE), 8 * e + 3 * k);
    let other = n - count(NODE) - count(WIRE) - count(SOURCE) - count(RANGE);
    let stats = [n, e, k, other, count(WIRE), count(SOURCE), count(RANGE)];
    std::println!(
        "{:?} log {} height {h} [U,E,K,hash,wiring,source,range] {stats:?}",
        exec.air(),
        exec.app.log_rows
    );
    assert!(100 * n <= 85 * h);
    Ok(stats)
}
#[test]
fn leanpcs_materialized() -> Result<()> {
    assert_eq!(
        measure(&sizing::<false>(22, 32)?)?,
        [424_975, 19_306, 15_530, 138_271, 24_298, 53_176, 8192]
    );
    assert_eq!(
        measure(&sizing::<true>(22, 32)?)?,
        [554_297, 25_432, 21_180, 175_585, 32_643, 70_881, 8192]
    );
    #[cfg(feature = "test-vectors")]
    assert_eq!(
        measure(&fixture::execution()?)?,
        [358_790, 16_020, 11_667, 117_513, 20_481, 49_443, 8192]
    );
    Ok(())
}

/// Regenerate with fresh OS entropy. Changing the masks changes every
/// downstream proof, even though the fixed commitment stays identical.
#[test]
#[ignore = "full client prover, set LEANPCS_OUTPUT to save a new masked proof"]
fn real_membership_client() -> Result<()> {
    use starkryoshka_membership::{Index, prove, statement::Secret};
    let secret = Secret {
        x: [3; 32],
        siblings: vec![],
        directions: 0,
    };
    let public = secret.statement();
    let index = Index::<Poseidon2<false>>::new(18, 0).map_err(|_| RvmError::Statement)?;
    let vk = index.verifying_key();
    let proof = prove(&index, &public, &secret).map_err(|_| RvmError::Relation)?;
    let exec = Execution::new(&vk, &public, &proof)?;
    assert_eq!(measure(&exec)?[0], 358_790);
    if let Some(dir) = std::env::var_os("LEANPCS_OUTPUT") {
        let mut data = Sponge::encode(vk.root).to_vec();
        data.extend(public.msg);
        data.extend(&proof.stream);
        for p in proof.openings {
            data.extend(
                u32::try_from(p.len())
                    .map_err(|_| RvmError::Encoding)?
                    .to_le_bytes(),
            );
            data.extend(p);
        }
        std::fs::write(std::path::PathBuf::from(dir).join("leanpcs.client"), data)
            .map_err(|_| RvmError::Encoding)?;
    }
    Ok(())
}
