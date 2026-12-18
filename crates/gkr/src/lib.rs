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
pub use prover::{Proof, ProverMasks};
use starkryoshka_field::Fp;
use starkryoshka_transcript::{
    Digest, TranscriptError,
    protocol::{Coins, Suite},
};
use starkryoshka_whir::LinearClaim;
pub use starkryoshka_whir::WrapMode;

const MAX_N: usize = 20;
const MAX_COLUMNS: usize = 64;
const MAX_MASK: usize = MAX_N + 3 * MAX_N * (MAX_N + 1) / 2;

/// Trusted configuration. Bind all witness and setup commitments, public
/// inputs and the circuit to `context` before sampling any GKR coins.
#[derive(Clone, Copy)]
pub struct Config<D = Digest> {
    /// Logarithm of the number of rows.
    pub n: u8,
    /// Verifier-selected policy.
    pub mode: WrapMode,
    /// External statement digest.
    pub context: D,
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
    /// Private randomness failure.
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
#[must_use = "authenticate the terminal columns and any deferred masks"]
pub struct Reduction<D = Digest> {
    point: Point,
    values: [Fp; MAX_COLUMNS],
    len: usize,
    /// Final transcript digest for the enclosing PCS.
    pub context: D,
    /// Private linear obligation against the same precommitted witness.
    pub mask: Option<DeferredMask>,
    /// Interpolated leaf numerator and denominator for lookup reductions.
    pub fraction: Option<[Fp; 2]>,
    /// Leaf selector, prepended to the column point for the fraction.
    pub selector: Option<Fp>,
}
impl<D> Reduction<D> {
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
/// A complete reduction's mask obligations, batched after its last response.
#[derive(Debug, PartialEq, Eq)]
pub struct DeferredMask {
    weights: [Fp; MAX_MASK],
    len: usize,
    value: Fp,
}

impl DeferredMask {
    /// Place the obligation at the circuit's reserved logical offset.
    #[must_use]
    pub fn claim(&self, offset: usize) -> LinearClaim<'_> {
        LinearClaim {
            offset,
            weights: &self.weights[..self.len],
            value: self.value,
        }
    }
}

/// Combined context and optional WHIR obligation for ordered reductions.
#[must_use = "pass the context and linear claim to the same WHIR opening"]
pub struct Batch<'a, D = Digest> {
    /// Transcript after binding every reduction and the reserved offset.
    pub context: D,
    /// One linear claim over consecutive mask blocks, absent in public mode.
    pub linear: Option<LinearClaim<'a>>,
}

/// Stateless, bounded, allocation-free verifier.
pub struct GkrVerifier<H: Suite>(PhantomData<H>);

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
struct Session<H: Suite> {
    t: H::Channel,
    private: bool,
    masks: [Mask; MAX_N],
    count: usize,
}
fn small(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}
fn lerp(a: Fp, b: Fp, r: Fp) -> Fp {
    a + r * (b - a)
}
impl<D> Config<D> {
    fn validate(self, len: usize) -> Result<()> {
        if !(1..=MAX_N).contains(&usize::from(self.n)) || len > MAX_MASK {
            return Err(Error::Shape);
        }
        Ok(())
    }
}
impl<H: Suite> Session<H> {
    fn new(c: Config<H::Digest>, kind: u8, width: u8) -> Result<Self> {
        let mut t = H::session(c.mode as u8, c.context, b"gkr/v2")?;
        t.absorb(b"shape", 0, &[kind, c.n, width])?;
        Ok(Self {
            t,
            private: c.mode == WrapMode::Zk,
            masks: [Mask::default(); MAX_N],
            count: 0,
        })
    }
    fn reduce(&self, point: &Point, values: &[Fp]) -> Result<Reduction<H::Digest>> {
        let mut result = Reduction {
            point: *point,
            values: [Fp::ZERO; MAX_COLUMNS],
            len: values.len(),
            context: if self.private {
                H::Digest::default()
            } else {
                self.t.state()
            },
            mask: None,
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
        input: &Reader,
        len: usize,
        mut result: Reduction<H::Digest>,
    ) -> Result<Reduction<H::Digest>> {
        if !input.0.is_empty() {
            return Err(Error::Encoding);
        }
        if self.private {
            let mut weights = [Fp::ZERO; MAX_MASK];
            let value = self.batch(&mut weights[..len])?;
            result.context = self.t.state();
            result.mask = Some(DeferredMask {
                weights,
                len,
                value,
            });
        }
        Ok(result)
    }
}
#[cfg(all(test, feature = "prover"))]
use starkryoshka_transcript::Hasher;
#[cfg(all(test, feature = "prover"))]
mod tests;

/// Public relation for streaming proof decoding. Its shape is verifier-selected.
#[derive(Clone, Copy)]
pub enum Statement<'a> {
    /// Product degree and claimed Boolean sum.
    Product(u8, Fp),
    /// Quadratic or quintic gates with claimed sum zero.
    Gates(zerocheck::Gates<'a>),
    /// One table and one query column.
    Lookup,
}

impl Statement<'_> {
    /// Required logical slots in the witness, before WHIR expansion.
    ///
    /// # Errors
    /// Rejects unsupported dimensions or product degrees.
    pub fn mask_len(self, n: u8, mode: WrapMode) -> Result<usize> {
        let n = usize::from(n);
        if !(1..=MAX_N).contains(&n) {
            return Err(Error::Shape);
        }
        let len = match self {
            Self::Product(d @ (2 | 3 | 6), _) => 1 + n * usize::from(d),
            Self::Product(..) => return Err(Error::Shape),
            Self::Gates(g) => 1 + g.degree() * n,
            Self::Lookup => logup::mask_len(n),
        };
        Ok(if mode == WrapMode::Zk { len } else { 0 })
    }
}

impl<H: Suite> GkrVerifier<H> {
    /// Bind ordered reduction digests and combine their contiguous private
    /// mask blocks by successive powers of one fresh nonzero challenge.
    /// The caller pins the order, offset and common witness via the contexts.
    ///
    /// # Errors
    /// Rejects empty or mixed batches, invalid offsets and wrong scratch lengths.
    pub fn batch_reductions<'a>(
        mode: WrapMode,
        reductions: &[&Reduction<H::Digest>],
        offset: usize,
        weights: &'a mut [Fp],
    ) -> Result<Batch<'a, H::Digest>> {
        let offset32 = u32::try_from(offset).map_err(|_| Error::Shape)?;
        if reductions.is_empty()
            || reductions.len() > MAX_COLUMNS
            || (mode == WrapMode::NonZk && offset != 0)
        {
            return Err(Error::Shape);
        }
        let mut t = H::session(mode as u8, Default::default(), b"gkr/batch/v1")?;
        t.absorb(b"offset", 0, &offset32.to_be_bytes())?;
        let mut len = 0;
        for (i, r) in reductions.iter().enumerate() {
            if r.mask.is_some() != (mode == WrapMode::Zk) {
                return Err(Error::Shape);
            }
            len += r.mask.as_ref().map_or(0, |m| m.len);
            t.absorb_digest(b"reduction", small(i), &r.context)?;
        }
        if weights.len() != len || offset.checked_add(len).is_none_or(|end| end > 1 << MAX_N) {
            return Err(Error::Shape);
        }
        let linear = if mode == WrapMode::Zk {
            let eta = t.challenge_field(b"mask-merge", 0)?;
            if eta == Fp::ZERO {
                return Err(Error::Challenge);
            }
            let mut power = Fp::ONE;
            let mut value = Fp::ZERO;
            let mut dst = weights.iter_mut();
            for r in reductions {
                let m = r.mask.as_ref().ok_or(Error::Shape)?.claim(0);
                for (slot, &w) in dst.by_ref().take(m.weights.len()).zip(m.weights) {
                    *slot = power * w;
                }
                value += power * m.value;
                power *= eta;
            }
            Some(LinearClaim {
                offset,
                weights,
                value,
            })
        } else {
            None
        };
        Ok(Batch {
            context: t.state(),
            linear,
        })
    }

    /// Check the reduction. Authenticate all columns and deferred masks separately.
    ///
    /// # Errors
    /// Rejects malformed statements, wire data and failed relations.
    pub fn decode(
        c: Config<H::Digest>,
        statement: Statement,
        bytes: &[u8],
    ) -> Result<Reduction<H::Digest>> {
        match statement {
            Statement::Product(d, sum) => Self::verify_sumcheck(c, d, sum, bytes),
            Statement::Gates(gates) => Self::verify_zerocheck(c, gates, bytes),
            Statement::Lookup => Self::verify_logup_gkr(c, bytes),
        }
    }
}
