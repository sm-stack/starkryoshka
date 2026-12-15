//! Low-bit-first GKR reductions. The enclosing verifier must authenticate
//! every returned column evaluation against the roots bound into the context.
#![cfg_attr(not(feature = "std"), no_std)]
#[cfg(feature = "alloc")]
extern crate alloc;
pub mod logup;
pub mod mle;
#[cfg(feature = "prover")]
mod prover;
pub mod sumcheck;
pub mod zerocheck;
use core::marker::PhantomData;
#[cfg(feature = "prover")]
pub use prover::Proof;
use starkryoshka_field::Fp;
use starkryoshka_transcript::{Digest, Hasher, Transcript, TranscriptError};
pub use starkryoshka_whir::WrapMode;
use starkryoshka_whir::{WhirParams, WhirVerifier};

const MAX_N: usize = 20;
const MAX_COLUMNS: usize = 64;
const MAX_MASK: usize = MAX_N + 3 * MAX_N * (MAX_N + 1) / 2;

/// Trusted configuration. Bind all witness and setup commitments, public
/// inputs and the circuit to `context` before sampling any GKR coins.
#[derive(Clone, Copy)]
pub struct Config<'a> {
    /// Logarithm of the number of rows.
    pub n: u8,
    /// Verifier-selected policy.
    pub mode: WrapMode,
    /// External statement digest.
    pub context: Digest,
    /// Pinned private witness-only WHIR schedule, absent for public proofs.
    pub mask_params: Option<WhirParams<'a>>,
}
/// Malformed input, false relation or commitment failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Invalid dimensions, gates or policy.
    Shape,
    /// Truncated, noncanonical or trailing bytes.
    Encoding,
    /// Incorrect algebraic identity.
    Relation,
    /// Lookup denominator vanished.
    Pole,
    /// Degenerate masking challenge.
    Challenge,
    /// Transcript failure.
    Transcript(TranscriptError),
    /// Mask commitment failure.
    Pcs(starkryoshka_whir::Error),
}
impl From<TranscriptError> for Error {
    fn from(e: TranscriptError) -> Self {
        Self::Transcript(e)
    }
}
impl From<starkryoshka_whir::Error> for Error {
    fn from(e: starkryoshka_whir::Error) -> Self {
        Self::Pcs(e)
    }
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "GKR {self:?}")
    }
}
impl core::error::Error for Error {}
type Result<T> = core::result::Result<T, Error>;

/// One reduced batch. This is a partial verification result until the
/// caller checks `values()` at `point()` against the committed columns.
#[derive(Debug, PartialEq, Eq)]
#[must_use = "authenticate the terminal column evaluations"]
pub struct Reduction {
    point: Point,
    values: [Fp; MAX_COLUMNS],
    len: usize,
    /// Final transcript digest for the enclosing PCS.
    pub context: Digest,
    /// Authenticated private mask root, if present.
    pub mask_root: Option<Digest>,
    /// Interpolated leaf numerator and denominator for lookup reductions.
    pub fraction: Option<[Fp; 2]>,
    /// Leaf selector, prepended to the column point for the fraction.
    pub selector: Option<Fp>,
}
impl Reduction {
    /// Column evaluation point, least significant coordinate first.
    #[must_use]
    pub fn point(&self) -> &[Fp] {
        &self.point.x[..self.point.n]
    }
    /// Ordered columns. Lookup order is multiplicity, table, query.
    #[must_use]
    pub fn values(&self) -> &[Fp] {
        &self.values[..self.len]
    }
    /// Construct the WHIR claim for a witness column and optional fixed column.
    ///
    /// # Errors
    /// Rejects column indices outside this reduction.
    pub fn claim(
        &self,
        witness: usize,
        setup: Option<usize>,
    ) -> Result<starkryoshka_whir::Claim<'_>> {
        let get = |i: usize| self.values().get(i).copied().ok_or(Error::Shape);
        Ok(starkryoshka_whir::Claim {
            point: self.point(),
            value: get(witness)?,
            setup: setup.map(get).transpose()?.unwrap_or(Fp::ZERO),
        })
    }
}
/// Stateless, bounded, allocation-free verifier.
pub struct GkrVerifier<H: Hasher>(PhantomData<H>);

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (word, tail) = self.0.split_at_checked(N).ok_or(Error::Encoding)?;
        self.0 = tail;
        word.try_into().map_err(|_| Error::Encoding)
    }
    fn fields(&mut self, values: &mut [Fp]) -> Result<()> {
        for v in values {
            *v = Fp::from_be_bytes(&self.word()?).ok_or(Error::Encoding)?;
        }
        Ok(())
    }
}
#[derive(Clone, Copy, Default, Debug, Eq, PartialEq)]
struct Point {
    x: [Fp; MAX_N],
    n: usize,
}
impl Point {
    fn slice(&self) -> &[Fp] {
        &self.x[..self.n]
    }
}
#[derive(Clone, Copy, Default)]
struct Mask {
    point: Point,
    d: usize,
    sum: Fp,
    value: Fp,
}
struct Session<H: Hasher> {
    t: Transcript<H>,
    root: Option<Digest>,
    masks: [Mask; MAX_N],
    count: usize,
}
fn small(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}
fn lerp(a: Fp, b: Fp, r: Fp) -> Fp {
    a + r * (b - a)
}
impl Config<'_> {
    fn validate(self, len: usize) -> Result<()> {
        if !(1..=MAX_N).contains(&usize::from(self.n)) || len > MAX_MASK {
            return Err(Error::Shape);
        }
        match (self.mode, self.mask_params) {
            (WrapMode::NonZk, None) => Ok(()),
            (WrapMode::Zk, Some(p)) => {
                p.validate()?;
                if p.batch_size != 1 || p.wrap_mode != WrapMode::Zk || len > 1 << p.log_degree {
                    return Err(Error::Shape);
                }
                Ok(())
            }
            _ => Err(Error::Shape),
        }
    }
}
impl<H: Hasher> Session<H> {
    fn new(c: Config, kind: u8, width: u8, root: Option<Digest>) -> Result<Self> {
        let mut t = c.mode.init::<H>(0, 0, c.context, [0; 32], b"gkr/v1")?;
        t.absorb(b"shape", 0, &[kind, c.n, width])?;
        if let Some(ref digest) = root {
            t.absorb_digest(b"mask", 0, digest)?;
        }
        Ok(Self {
            t,
            root,
            masks: [Mask::default(); MAX_N],
            count: 0,
        })
    }
    fn read(c: Config, kind: u8, width: u8, len: usize, input: &mut Reader) -> Result<Self> {
        c.validate(len)?;
        let root = if c.mode == WrapMode::Zk {
            Some(input.word()?)
        } else {
            None
        };
        Self::new(c, kind, width, root)
    }
    fn reduce(&self, point: &Point, values: &[Fp]) -> Result<Reduction> {
        let mut result = Reduction {
            point: *point,
            values: [Fp::ZERO; MAX_COLUMNS],
            len: values.len(),
            context: self.t.state(),
            mask_root: self.root,
            fraction: None,
            selector: None,
        };
        result
            .values
            .get_mut(..values.len())
            .ok_or(Error::Shape)?
            .copy_from_slice(values);
        Ok(result)
    }
    // Aggregate the two linear functionals for every mask only after
    // absorbing all responses. Each coefficient occupies a disjoint slot.
    fn batch(&mut self, weights: &mut [Fp]) -> Result<Fp> {
        let eta = self.t.challenge_field(b"mask-batch", 0)?;
        if eta == Fp::ZERO {
            return Err(Error::Challenge);
        }
        let mut total = Fp::ZERO;
        let mut a = Fp::ONE;
        let mut offset = 0;
        for m in &self.masks[..self.count] {
            let b = a * eta;
            total += a * m.sum + b * m.value;
            let half = a * Fp::from_u64(1 << (m.point.n - 1));
            weights[offset] = half.double() + b;
            offset += 1;
            for &x in m.point.slice() {
                let mut v = b;
                for _ in 0..m.d {
                    v *= x;
                    weights[offset] = half + v;
                    offset += 1;
                }
            }
            a = b * eta;
        }
        if offset != weights.len() {
            return Err(Error::Shape);
        }
        Ok(total)
    }
    fn finish(
        mut self,
        c: Config,
        input: &Reader,
        len: usize,
        mut result: Reduction,
    ) -> Result<Reduction> {
        if let (Some(root), Some(p)) = (self.root, c.mask_params) {
            let mut buf = [Fp::ZERO; MAX_MASK];
            let w = &mut buf[..len];
            let value = self.batch(w)?;
            result.context = self.t.state();
            WhirVerifier::<H>::verify_linear(p, result.context, root, w, value, input.0)?;
        } else if !input.0.is_empty() {
            return Err(Error::Encoding);
        }
        Ok(result)
    }
}
#[cfg(all(test, feature = "prover"))]
mod tests;

/// Public relation for streaming proof decoding. Its shape is verifier-selected.
#[derive(Clone, Copy)]
pub enum Statement<'a> {
    /// Product degree and claimed Boolean sum.
    Product(u8, Fp),
    /// Quadratic gates with claimed sum zero.
    Gates(zerocheck::Gates<'a>),
    /// One table and one query column.
    Lookup,
}

impl<H: Hasher> GkrVerifier<H> {
    /// Decode a complete canonical proof and check the reduction, including
    /// any private mask opening. Authenticate the returned columns separately.
    ///
    /// # Errors
    /// Rejects malformed statements, wire data and failed relations.
    pub fn decode(c: Config, statement: Statement, bytes: &[u8]) -> Result<Reduction> {
        match statement {
            Statement::Product(d, sum) => Self::verify_sumcheck(c, d, sum, bytes),
            Statement::Gates(gates) => Self::verify_zerocheck(c, gates, bytes),
            Statement::Lookup => Self::verify_logup_gkr(c, bytes),
        }
    }
}
