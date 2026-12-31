//! Run the actual process-wide dispatch twice, first unregistered and then
//! with independent dense CPU commitments. No driver or toolkit is loaded.
use crate::{Result, reference::input};
use starkryoshka_beep::{self as beep, accelerator as b};
use starkryoshka_field::{Ef, Element, Fp};
use starkryoshka_merkle::{
    MerkleTree, hash_field_leaf,
    quaternary::{self, Poseidon2Merkle4},
};
use starkryoshka_transcript::{
    Domain, Hasher, Keccak256Hasher as K, Transcript, TranscriptError,
    grinding::{GRINDER, Grinder},
    poseidon2::{Digest, StageATranscript, encode},
    protocol::Coins,
};
use starkryoshka_whir::{self as whir, accelerator as w};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering::Relaxed},
};

struct CpuMock;
static CALLS: [AtomicUsize; 7] = [const { AtomicUsize::new(0) }; 7];

impl Grinder for CpuMock {
    fn stage_a(
        &self,
        capacity: Digest,
        bits: u32,
    ) -> std::result::Result<Option<u64>, TranscriptError> {
        CALLS[0].fetch_add(1, Relaxed);
        if bits == 63 {
            return Ok(Some(starkryoshka_field::MODULUS));
        }
        Ok((0..starkryoshka_field::MODULUS).find(|&n| {
            StageATranscript::new(capacity)
                .verify_grinding(0, bits, n)
                .is_ok()
        }))
    }
    fn keccak(
        &self,
        state: &[u8; 32],
        round: u32,
        bits: u32,
        first: u64,
    ) -> std::result::Result<Option<u64>, TranscriptError> {
        CALLS[1].fetch_add(1, Relaxed);
        if bits == 256 {
            return Ok(Some(first));
        }
        for n in first..=u64::MAX {
            let hash = K::hash(
                Domain::Grind,
                &[state, &round.to_be_bytes(), &n.to_be_bytes()],
            )?;
            if (0..bits).all(|i| hash[i as usize / 8] & (128 >> (i % 8)) == 0) {
                return Ok(Some(n));
            }
        }
        Ok(None)
    }
}

struct Dense {
    base: Vec<Fp>,
    tree: Poseidon2Merkle4,
    rows: Vec<Vec<Fp>>,
}
impl Dense {
    fn build<T: starkryoshka_field::Coefficient + Element>(
        table: &[T],
        log: u32,
    ) -> std::result::Result<Self, whir::Error> {
        let mut code = table.to_vec();
        code.resize(1 << log, T::default());
        starkryoshka_field::coset_ntt_in_place(&mut code, Fp::COSET_SHIFT).unwrap();
        let count = code.len() / 16;
        let mut rows = Vec::new();
        let mut leaves = Vec::new();
        for j in 0..count {
            let row: Vec<_> = code[j..].iter().step_by(count).copied().collect();
            leaves.push(quaternary::leaf(j as u64, &row)?);
            rows.push(
                row.iter()
                    .flat_map(Element::coefficients)
                    .copied()
                    .collect(),
            );
        }
        Ok(Self {
            base: Vec::new(),
            tree: Poseidon2Merkle4::build(leaves)?,
            rows,
        })
    }
}
static FOLDED: AtomicUsize = AtomicUsize::new(0);
impl w::Resident for Dense {
    fn project(
        &self,
        setup: &dyn w::Resident,
        alpha: Ef,
        n: usize,
        term: &whir::Tensor<'_>,
    ) -> std::result::Result<Option<w::Projection>, whir::Error> {
        let Some(s) = (setup as &dyn std::any::Any).downcast_ref::<Dense>() else {
            return Ok(None);
        };
        let mut rows = term.rows.to_vec();
        rows.resize(n, Ef::ZERO);
        let table: Vec<Ef> = (0..n)
            .map(|r| {
                term.cols
                    .iter()
                    .enumerate()
                    .map(|(c, &v)| {
                        let i = c * n + r;
                        v * (Ef::from_base(self.base[i]) + alpha * s.base[i])
                    })
                    .sum()
            })
            .collect();
        let dot = table.iter().zip(&rows).map(|(&a, &b)| a * b).sum();
        Ok(Some((dot, Box::new(Products(table, rows)))))
    }
    fn expand(
        &self,
        setup: &dyn w::Resident,
        [eq, scaled]: [&[Ef]; 2],
        terms: &[whir::Tensor<'_>],
    ) -> std::result::Result<Option<Box<dyn w::Dense>>, whir::Error> {
        let Some(s) = (setup as &dyn std::any::Any).downcast_ref::<Dense>() else {
            return Ok(None);
        };
        let n = self.base.len() / eq.len();
        let mut table = vec![Ef::ZERO; n];
        let mut weights = table.clone();
        for i in 0..n {
            table[i] = (0..eq.len())
                .map(|k| {
                    let j = i * eq.len() + k;
                    eq[k] * self.base[j] + scaled[k] * s.base[j]
                })
                .sum();
            for t in terms {
                let m = t.rows.len();
                if let Some(&c) = t.cols.get(i / m) {
                    weights[i] += c * t.rows[i % m];
                }
            }
        }
        FOLDED.fetch_add(1, Relaxed);
        Ok(Some(Box::new(Products(table, weights))))
    }
    fn fold_pair(
        &self,
        setup: &dyn w::Resident,
        [eq, scaled]: [&[Ef]; 2],
        log: u32,
        out: &mut [Ef],
    ) -> std::result::Result<Option<Arc<dyn w::Resident>>, whir::Error> {
        let Some(setup) = (setup as &dyn std::any::Any).downcast_ref::<Dense>() else {
            return Ok(None);
        };
        for (i, x) in out.iter_mut().enumerate() {
            *x = (0..eq.len())
                .map(|k| {
                    let j = i * eq.len() + k;
                    eq[k] * self.base[j] + scaled[k] * setup.base[j]
                })
                .sum();
        }
        FOLDED.fetch_add(1, Relaxed);
        w::Accelerator::commit(&CpuMock, w::Table::Extension(out), log)
    }
    fn root(&self) -> Digest {
        self.tree.root()
    }
    fn open(&self, ids: &[u64]) -> std::result::Result<(Vec<Fp>, Vec<Digest>), whir::Error> {
        Ok((
            ids.iter()
                .flat_map(|&i| self.rows[i as usize].iter().copied())
                .collect(),
            self.tree.open(ids)?,
        ))
    }
}
impl w::Accelerator for CpuMock {
    fn commit(
        &self,
        table: w::Table<'_>,
        log: u32,
    ) -> std::result::Result<Option<Arc<dyn w::Resident>>, whir::Error> {
        let tree = match table {
            w::Table::Base(t) => {
                CALLS[2].fetch_add(1, Relaxed);
                let mut tree = Dense::build(t, log)?;
                tree.base = t.to_vec();
                tree
            }
            w::Table::Extension(t) => {
                CALLS[3].fetch_add(1, Relaxed);
                Dense::build(t, log)?
            }
        };
        Ok(Some(Arc::new(tree)))
    }
    fn dense(
        &self,
        t: &[Ef],
        w: &[Ef],
        _: usize,
    ) -> std::result::Result<Option<Box<dyn w::Dense>>, whir::Error> {
        Ok(Some(Box::new(Products(t.to_vec(), w.to_vec()))))
    }
}

// Sample all 64 columns of each real membership table. Retain the
// profile's blowup but bound the independent dense mock to 2^14 points.
pub(crate) fn leanpcs_openings(params: whir::WhirParams<'_>, tables: [&[Fp]; 4]) -> Result<()> {
    use w::Accelerator;
    let domain = params.log_degree + params.log_inv_rate;
    assert_eq!(domain, 28);
    assert!(crate::reference::supports_domain(params.log_degree, domain));
    let log = 14;
    let omega = Fp::two_adic_root_of_unity(log)?;
    let ids = [0, 1, 7, 511, 1023];
    for table in tables {
        let coeff: Vec<_> = table.iter().step_by(1 << (domain - log)).copied().collect();
        assert_eq!(coeff.len(), 1 << (log - params.log_inv_rate));
        let mock = CpuMock
            .commit(w::Table::Base(&coeff), log)?
            .ok_or("mock declined")?;
        let (values, siblings) = mock.open(&ids)?;
        assert_eq!(values.len(), ids.len() * 16);
        let leaves: Vec<_> = values
            .as_chunks::<16>()
            .0
            .iter()
            .map(|row| row.as_slice())
            .collect();
        for (&id, leaf) in ids.iter().zip(&leaves) {
            for (j, &value) in leaf.iter().enumerate() {
                let x = Fp::COSET_SHIFT * omega.pow(id + 1024 * j as u64);
                let expected = coeff.iter().rev().fold(Fp::ZERO, |acc, &c| acc * x + c);
                assert_eq!(value, expected);
            }
        }
        quaternary::Tree {
            height: (log - 4) / 2,
            root: mock.root(),
        }
        .verify(
            &ids,
            &leaves,
            &siblings,
            &mut [quaternary::Scratch::default(); 5],
        )?;
    }
    Ok(())
}

struct Products(Vec<Ef>, Vec<Ef>);
impl w::Dense for Products {
    fn commit(&self, log: u32) -> std::result::Result<Option<Arc<dyn w::Resident>>, whir::Error> {
        w::Accelerator::commit(&CpuMock, w::Table::Extension(&self.0), log)
    }
    fn evaluate(&mut self, x: Ef) -> std::result::Result<Ef, whir::Error> {
        Ok(self.0.iter().rev().fold(Ef::ZERO, |v, &c| v * x + c))
    }
    fn combine(&mut self, terms: &[(Ef, Ef)]) -> std::result::Result<(), whir::Error> {
        for &(x, y) in terms {
            let mut power = y;
            for w in &mut self.1 {
                *w += power;
                power *= x;
            }
        }
        Ok(())
    }
    fn fold(&mut self, x: Ef) -> std::result::Result<(), whir::Error> {
        CALLS[4].fetch_add(1, Relaxed);
        for t in [&mut self.0, &mut self.1] {
            *t = t
                .as_chunks::<2>()
                .0
                .iter()
                .map(|v| v[0] + (v[1] - v[0]) * x)
                .collect();
        }
        Ok(())
    }
    fn messages(&mut self) -> std::result::Result<[Ef; 2], whir::Error> {
        CALLS[5].fetch_add(1, Relaxed);
        Ok([Ef::ZERO, Ef::from_u64(2)].map(|x| {
            self.0
                .as_chunks::<2>()
                .0
                .iter()
                .zip(self.1.as_chunks::<2>().0.iter())
                .map(|(a, b)| (a[0] + (a[1] - a[0]) * x) * (b[0] + (b[1] - b[0]) * x))
                .sum()
        }))
    }
    fn read(
        self: Box<Self>,
        t: Option<&mut [Ef]>,
        w: &mut [Ef],
    ) -> std::result::Result<(), whir::Error> {
        if let Some(t) = t {
            t.copy_from_slice(&self.0);
        }
        w.copy_from_slice(&self.1);
        Ok(())
    }
}
struct Binary(MerkleTree<K>);
impl b::Resident<[u8; 32]> for Binary {
    fn root(&self) -> [u8; 32] {
        self.0.root()
    }
    fn open(&self, ids: &[u64]) -> std::result::Result<Vec<[u8; 32]>, beep::Error> {
        Ok(self.0.open_multi(ids)?)
    }
}
impl b::Encoder for CpuMock {
    fn keccak(
        &self,
        r: u8,
        log: u32,
        polys: &[Vec<Fp>],
    ) -> std::result::Result<Option<Box<dyn b::Resident<[u8; 32]>>>, beep::Error> {
        CALLS[6].fetch_add(1, Relaxed);
        let leaves = beep::encode(r, log, polys, |first, values, out| {
            for (i, d) in out.iter_mut().enumerate() {
                let row: Vec<_> = values.iter().map(|v| v[i]).collect();
                *d = hash_field_leaf::<K, Fp>(r, first + i as u64, &row)?;
            }
            Ok(())
        })?;
        Ok(Some(Box::new(Binary(MerkleTree::from_leaf_digests(
            r, &leaves,
        )?))))
    }
    fn recursive(
        &self,
        _: u8,
        _: &[Vec<Fp>],
    ) -> std::result::Result<Option<Box<dyn b::Resident<Digest>>>, beep::Error> {
        Ok(None)
    }
}

fn proofs() -> Result<Vec<u8>> {
    let mut t = Transcript::<K>::init(0, 0, [7; 32], [0; 32], b"mock")?;
    let mut bytes = t.grind_from(3, 8, 97)?.to_be_bytes().to_vec();
    bytes.extend(t.state());
    let mut stage = StageATranscript::new([Fp::ONE; 4]);
    bytes.extend(stage.grind(0, 9)?.to_be_bytes());
    bytes.extend(stage.challenge_field(b"after", 1)?.to_be_bytes());
    // The larger release shape crosses a commitment boundary with
    // both vectors still resident, then returns to the host for closing.
    let params = if cfg!(debug_assertions) {
        whir::WhirParams {
            log_degree: 14,
            folding_factors: &[4, 4],
            domain_shrink: &[2, 1],
            num_queries: &[12, 8],
            grinding_bits_queries: &[5, 4],
            num_ood_samples: &[1],
            ..whir::DUAL_N22
        }
    } else {
        whir::WhirParams {
            log_degree: 18,
            folding_factors: &[4, 4, 4],
            domain_shrink: &[2, 2, 1],
            num_queries: &[12, 8, 8],
            grinding_bits_queries: &[5, 4, 4],
            num_ood_samples: &[1, 1],
            ..whir::DUAL_N22
        }
    };
    // Also exercise leanVM's odd degree and 8x blowup on smaller domains.
    for params in [
        params,
        whir::WhirParams {
            log_degree: params.log_degree + 1,
            log_inv_rate: 3,
            ..params
        },
    ] {
        let n = 1 << params.log_degree;
        let setup = Arc::new(input(n));
        let shared = whir::SharedSetup::new(params, setup.clone(), true)?;
        let rows = n / 64;
        let terms = [64, 20].map(|cols| whir::Tensor {
            rows: (0..rows).map(|i| Ef::from_u64((i + cols) as u64)).collect(),
            cols: (0..cols)
                .map(|j| Ef([Fp::ONE, Fp::TWO, Fp::from_u64(j as u64)]))
                .collect(),
        });
        let dot = |v: &[Fp]| -> Ef {
            v.iter()
                .enumerate()
                .map(|(i, &x)| {
                    let w: Ef = terms
                        .iter()
                        .filter_map(|t| t.cols.get(i / rows).map(|&c| c * t.rows[i % rows]))
                        .sum();
                    w * x
                })
                .sum()
        };
        for witness in [input(n), vec![Fp::ZERO; n]] {
            let pair = if let Some(provider) = w::ACCELERATOR.get()
                && witness.iter().any(|&v| v != Fp::ZERO)
            {
                let import = |v: &[Fp]| {
                    provider
                        .commit(w::Table::Base(v), params.log_degree + params.log_inv_rate)
                        .map(Option::unwrap)
                };
                whir::StagedSetup::from_resident(params, import(&setup)?)?
                    .attach_resident(import(&witness)?)?
            } else {
                shared.staged().attach_stage_a(&witness)?
            };
            let (a, b) = pair.roots();
            bytes.extend(encode(a));
            bytes.extend(encode(b));
            bytes.extend(
                pair.prove_direct_dual(
                    [Fp::TWO; 4],
                    &terms,
                    witness[0].into(),
                    setup[0].into(),
                    dot(&witness),
                    dot(&setup),
                )?
                .encode(),
            );
        }
    }
    let params = beep::Params {
        domain_log: [13, 8],
        ..beep::Params::TEST
    };
    let table = input(beep::SIZE);
    let weights = vec![Ef::ONE; table.len()];
    let c = beep::Committed::<K>::new(params, &table)?;
    t.absorb_digest(b"root", 0, &c.root())?;
    bytes.extend(c.root());
    let (deep, raw) = c.deep(&mut t)?;
    bytes.extend(raw);
    bytes.extend(c.open(
        &mut t,
        &deep,
        &weights,
        table.into_iter().map(Ef::from_base).sum(),
    )?);
    Ok(bytes)
}

#[test]
fn registered_prover_matches_unregistered_bytes() -> Result<()> {
    let expected = proofs()?;
    assert!(GRINDER.set(Box::new(CpuMock)).is_ok());
    assert!(w::ACCELERATOR.set(Box::new(CpuMock)).is_ok());
    assert!(b::ENCODER.set(Box::new(CpuMock)).is_ok());
    let actual = proofs()?;
    assert_eq!(actual.len(), expected.len());
    assert_eq!(actual.iter().zip(expected).position(|(&a, b)| a != b), None);
    assert!(CALLS.iter().all(|n| n.load(Relaxed) > 0));
    assert_eq!(CALLS[6].load(Relaxed), 2);
    assert!(FOLDED.load(Relaxed) > 0);
    // Invalid accelerator results cannot advance either transcript.
    let mut stage = StageATranscript::new([Fp::ONE; 4]);
    assert_eq!(stage.grind(0, 63), Err(TranscriptError::InvalidNonce));
    assert_eq!(stage.state(), [Fp::ONE; 4]);
    let mut t = Transcript::<K>::init(0, 0, [7; 32], [0; 32], b"mock")?;
    let before = t.state();
    assert_eq!(t.grind(3, 256), Err(TranscriptError::InvalidNonce));
    assert_eq!(t.state(), before);
    Ok(())
}

// Run separately from the CpuMock registration in a fresh test process.
#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires a compiled CUBIN and an NVIDIA device"]
fn cuda_resident_openings() -> Result<()> {
    use w::Accelerator;
    crate::install()?;
    crate::rows::tests::device()?;
    crate::guest_tests::compare();
    let device = w::ACCELERATOR.get().unwrap();
    let ids = [0, 1, 3, 4, 9, 511, 4096, 16383];
    for a in [10, 12, 13, 14, 15, 16] {
        let base = input(1 << a);
        let ext = crate::reference::extensions(&crate::reference::lanes(&input(3 << a)));
        for extension in [false, true] {
            let table = || {
                if extension {
                    w::Table::Extension(&ext)
                } else {
                    w::Table::Base(&base)
                }
            };
            let cpu = CpuMock.commit(table(), 18)?.unwrap();
            let gpu = device.commit(table(), 18)?.ok_or("CUDA declined WHIR")?;
            assert_eq!(cpu.root(), gpu.root());
            assert_eq!(cpu.open(&ids)?, gpu.open(&ids)?);
            if !extension && a >= 14 {
                let weights = [&ext[..16], &ext[16..32]];
                let term = whir::Tensor {
                    rows: (&ext[..4096]).into(),
                    cols: ext[1..5].to_vec(),
                };
                let unit = whir::Tensor {
                    rows: vec![Ef::ONE].into(),
                    cols: vec![Ef::ONE],
                };
                // The unit vector leaves its padding to the device.
                for term in [&unit, &term] {
                    let (claim, mut left) = cpu.project(&*cpu, ext[0], 4096, term)?.unwrap();
                    let (dot, mut right) = gpu.project(&*gpu, ext[0], 4096, term)?.unwrap();
                    assert_eq!(claim, dot);
                    assert_eq!(left.messages()?, right.messages()?);
                }
                let terms = [whir::Tensor {
                    rows: (&ext[..256]).into(),
                    cols: term.cols,
                }];
                let mut left = cpu.expand(&*cpu, weights, &terms)?.unwrap();
                let mut right = gpu.expand(&*gpu, weights, &terms)?.unwrap();
                assert_eq!(left.evaluate(ext[3])?, right.evaluate(ext[3])?);
                let shifts = [(ext[3], ext[1]), (Ef::ZERO, ext[4]), (Ef::TWO, ext[5])];
                left.combine(&shifts)?;
                right.combine(&shifts)?;
                assert_eq!(left.messages()?, right.messages()?);
                let mut expected = vec![Ef::ZERO; base.len() / 16];
                let mut got = expected.clone();
                let c = cpu.fold_pair(&*cpu, weights, 18, &mut expected)?.unwrap();
                let g = gpu.fold_pair(&*gpu, weights, 18, &mut got)?.unwrap();
                assert_eq!(expected, got);
                assert_eq!(c.root(), g.root());
                assert_eq!(c.open(&ids)?, g.open(&ids)?);
            }
        }
        if a >= 14 {
            let mut cpu = CpuMock.dense(&ext, &ext, 4)?.unwrap();
            let mut gpu = device.dense(&ext, &ext, 4)?.unwrap();
            for &x in &ext[43..47] {
                assert_eq!(cpu.messages()?, gpu.messages()?);
                cpu.fold(x)?;
                gpu.fold(x)?;
            }
            let read = |pair: Box<dyn w::Dense>| -> Result<_> {
                let mut x = vec![Ef::ZERO; ext.len() / 16];
                let mut y = x.clone();
                pair.read(Some(&mut x), &mut y)?;
                Ok((x, y))
            };
            let folded = gpu.commit(18)?.unwrap();
            let expected = read(cpu)?;
            let reference = CpuMock
                .commit(w::Table::Extension(&expected.0), 18)?
                .unwrap();
            assert_eq!(reference.root(), folded.root());
            assert_eq!(reference.open(&ids)?, folded.open(&ids)?);
            assert_eq!(expected, read(gpu)?);
        }
    }
    // The upper half of recursive D1 is padding and cannot be opened.
    let polys: Vec<_> = input(96 * 128).chunks(128).map(<[Fp]>::to_vec).collect();
    let encoder = b::ENCODER.get().unwrap();
    let tree = encoder.recursive(1, &polys)?.ok_or("CUDA declined D1")?;
    let last = (1 << 21) - 1;
    assert_eq!(tree.open(&[last])?.len(), 33);
    for ids in [&[last + 1][..], &[last, last + 1], &[0, (1 << 22) - 1]] {
        assert!(tree.open(ids).is_err());
    }
    let grinder = GRINDER.get().unwrap();
    let seed = [Fp::TWO; 4];
    assert_eq!(grinder.stage_a(seed, 17)?, CpuMock.stage_a(seed, 17)?);
    assert_eq!(
        grinder.keccak(&[3; 32], 7, 17, 55)?,
        CpuMock.keccak(&[3; 32], 7, 17, 55)?
    );
    Ok(())
}

use starkryoshka_rvm::{RvmError, accelerator as row, fixed};

struct MockRows(Box<dyn row::Rows>);
static ROW_FOLDS: AtomicUsize = AtomicUsize::new(0);

impl row::Accelerator for CpuMock {
    fn start(
        &self,
        job: row::Job<'_>,
    ) -> std::result::Result<Option<Box<dyn row::Rows>>, RvmError> {
        if matches!(job, row::Job::Outer(..)) {
            return Ok(Some(crate::rows::tests::packed_session(job).unwrap()));
        }
        if !matches!(job, row::Job::Fixed(..)) {
            return Ok(None);
        }
        Ok(Some(Box::new(MockRows(
            crate::rows::tests::packed_session(job).unwrap(),
        ))))
    }
}

impl row::Rows for MockRows {
    fn samples(&mut self, eq: &[Ef], skip: u16) -> std::result::Result<[Ef; 9], RvmError> {
        assert_eq!(skip, 0);
        self.0.samples(eq, skip)
    }
    fn fold(&mut self, coin: Ef, tail: &mut [Ef]) -> std::result::Result<(), RvmError> {
        let round = ROW_FOLDS.fetch_add(1, Relaxed) + 1;
        let remaining = (1 << fixed::LOG) >> round;
        assert!(remaining >= row::TAIL);
        assert_eq!(tail.is_empty(), remaining > row::TAIL);
        self.0.fold(coin, tail)
    }
}

#[test]
fn outer_n17_mock_parity() -> Result<()> {
    crate::rows::tests::outer_rows(Some(&CpuMock))
}

#[test]
fn registered_rows_resume_native_prefix() -> Result<()> {
    use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
    use starkryoshka_transcript::poseidon2::decode;
    let raw = include_bytes!("../../../core/rvm/fixtures/shrink_n20.statement");
    let (public, table) = fixed::materialize(
        decode(include_bytes!(
            "../../../core/rvm/fixtures/shrink_n20.program"
        ))
        .ok_or("program")?,
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: raw[1..33].try_into()?,
            public_values_hash: raw[33..65].try_into()?,
        },
        include_bytes!("../../../core/rvm/fixtures/shrink_n20.bin"),
    )?;
    let prove = || fixed::prefix(public, &table, [Fp::ONE; 4]);
    let cpu = prove()?;
    assert!(row::ACCELERATOR.set(Box::new(CpuMock)).is_ok());
    let accelerated = prove()?;
    assert_eq!(ROW_FOLDS.load(Relaxed), fixed::LOG - 8);
    assert_eq!(accelerated.bytes, cpu.bytes);
    assert_eq!(accelerated.state, cpu.state);
    assert_eq!(accelerated.public, cpu.public);
    assert_eq!(accelerated.weights, cpu.weights);
    assert_eq!(accelerated.value, cpu.value);
    Ok(())
}

#[test]
fn split_geometric_weights_match_serial() {
    let x = Ef([Fp::TWO, Fp::ONE, Fp::MINUS_ONE]);
    for log in [20, 22, 25, 26] {
        let n = 1usize << (log - 4);
        for x in [Ef::ZERO, Ef::from_u64(37), x] {
            let mut lo = vec![Ef::ONE; 1024];
            for i in 1..1024 {
                lo[i] = lo[i - 1] * x;
            }
            let mut high = Ef::from_u64(7);
            let mut serial = high;
            for i in 0..n {
                assert_eq!(high * lo[i % 1024], serial);
                serial *= x;
                if i % 1024 == 1023 {
                    high *= x.pow(1024);
                }
            }
        }
    }
}
