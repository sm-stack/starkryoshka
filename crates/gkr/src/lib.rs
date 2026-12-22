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
use starkryoshka_field::Ef;
#[cfg(feature = "prover")]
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

// Sumcheck instances in execution order, one for each variable count.
// Coefficient (j, t) of an instance starts at slot stride * j + 4 * (t - 1)
// and its constant term follows the last variable. The three coordinates
// occupy consecutive slots. Aligned powers keep the functional a tensor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    first: usize,
    last: usize,
    degree: usize,
}
impl Shape {
    fn stride(self) -> usize {
        4 * self.degree.next_power_of_two()
    }
    fn len(self) -> usize {
        (self.first..=self.last)
            .map(|n| (n + 1) * self.stride())
            .sum()
    }
    fn coefficients(self) -> usize {
        (self.first..=self.last).map(|n| 1 + n * self.degree).sum()
    }
    fn slots(self) -> impl Iterator<Item = usize> {
        let (d, stride) = (self.degree, self.stride());
        let mut base = 0;
        (self.first..=self.last).flat_map(move |n| {
            let start = base;
            base += (n + 1) * stride;
            core::iter::once(start + n * stride)
                .chain((0..n * d).map(move |k| start + k / d * stride + 4 * (k % d)))
        })
    }
}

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
    values: [Ef; MAX_COLUMNS],
    len: usize,
    /// Final transcript digest for the enclosing PCS.
    pub context: D,
    /// Private linear obligation against the same precommitted witness.
    pub mask: Option<DeferredMask>,
    /// Interpolated leaf numerator and denominator for lookup reductions.
    pub fraction: Option<[Ef; 2]>,
    /// Leaf selector, prepended to the column point for the fraction.
    pub selector: Option<Ef>,
}
impl<D> Reduction<D> {
    /// Column evaluation point, least significant coordinate first.
    #[must_use]
    pub fn point(&self) -> &[Ef] {
        &self.point.x[..self.point.n]
    }
    /// Ordered columns. Lookup order is multiplicity, table, query.
    #[must_use]
    pub fn values(&self) -> &[Ef] {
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
            setup: setup.map(get).transpose()?.unwrap_or(Ef::ZERO),
        })
    }
}
/// A complete reduction's mask obligations, batched after its last response.
#[derive(Debug, PartialEq, Eq)]
pub struct DeferredMask {
    weights: [Ef; MAX_MASK],
    shape: Shape,
    value: Ef,
}

impl DeferredMask {
    /// Number of reserved base-field slots.
    #[must_use]
    pub fn slots(&self) -> usize {
        self.shape.len()
    }
    /// Expand over the reserved base slots at the circuit's logical offset.
    ///
    /// # Errors
    /// Rejects a scratch slice of any other length than [`Self::slots`].
    pub fn claim<'a>(&self, offset: usize, out: &'a mut [Ef]) -> Result<LinearClaim<'a>> {
        self.expand(Ef::ONE, out)?;
        Ok(LinearClaim {
            offset,
            weights: out,
            value: self.value,
        })
    }
    fn expand(&self, scale: Ef, out: &mut [Ef]) -> Result<()> {
        if out.len() != self.shape.len() {
            return Err(Error::Shape);
        }
        out.fill(Ef::ZERO);
        for (&w, slot) in self.weights.iter().zip(self.shape.slots()) {
            let mut w = scale * w;
            for dst in &mut out[slot..slot + 3] {
                *dst = w;
                // Multiply by u, with u^3 = u + 1.
                let [a, b, c] = w.0;
                w = Ef([c, a + c, b]);
            }
        }
        Ok(())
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
    fn fields(&mut self, values: &mut [Ef]) -> Result<()> {
        for v in values {
            *v = Ef::from_be_bytes(&self.word()?).ok_or(Error::Encoding)?;
        }
        Ok(())
    }
}
#[derive(Clone, Copy, Default, Debug, Eq, PartialEq)]
struct Point {
    x: [Ef; MAX_N],
    n: usize,
}
impl Point {
    fn slice(&self) -> &[Ef] {
        &self.x[..self.n]
    }
}
#[derive(Clone, Copy, Default)]
struct Mask {
    point: Point,
    d: usize,
    sum: Ef,
    value: Ef,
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
fn lerp(a: Ef, b: Ef, r: Ef) -> Ef {
    a + r * (b - a)
}
impl<D> Config<D> {
    fn validate(self, shape: Shape) -> Result<()> {
        if !(1..=MAX_N).contains(&usize::from(self.n)) || shape.coefficients() > MAX_MASK {
            return Err(Error::Shape);
        }
        Ok(())
    }
}
impl<H: Suite> Session<H> {
    // Gate sessions append the digest of the fixed terms in compact suites.
    fn new(c: Config<H::Digest>, kind: u8, width: u8, terms: &[u8]) -> Result<Self> {
        let mut params = [0; 35];
        params[..3].copy_from_slice(&[kind, c.n, width]);
        let end = 3 + terms.len();
        params
            .get_mut(3..end)
            .ok_or(Error::Shape)?
            .copy_from_slice(terms);
        Ok(Self {
            t: H::session_with(c.mode as u8, c.context, b"gkr/v3", &params[..end])?,
            private: c.mode == WrapMode::Zk,
            masks: [Mask::default(); MAX_N],
            count: 0,
        })
    }
    fn reduce(&self, point: &Point, values: &[Ef]) -> Result<Reduction<H::Digest>> {
        let mut result = Reduction {
            point: *point,
            values: [Ef::ZERO; MAX_COLUMNS],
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
    fn batch(&mut self, weights: &mut [Ef]) -> Result<Ef> {
        let eta = self.t.challenge_field(b"mask-batch", 0)?;
        if eta == Ef::ZERO {
            return Err(Error::Challenge);
        }
        let mut total = Ef::ZERO;
        let mut a = Ef::ONE;
        let mut offset = 0;
        for m in &self.masks[..self.count] {
            let b = a * eta;
            total += a * m.sum + b * m.value;
            let half = a * Ef::from_u64(1 << (m.point.n - 1));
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
        shape: Shape,
        mut result: Reduction<H::Digest>,
    ) -> Result<Reduction<H::Digest>> {
        if !input.0.is_empty() {
            return Err(Error::Encoding);
        }
        if self.private {
            let mut weights = [Ef::ZERO; MAX_MASK];
            let value = self.batch(&mut weights[..shape.coefficients()])?;
            result.context = self.t.state();
            result.mask = Some(DeferredMask {
                weights,
                shape,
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
    Product(u8, Ef),
    /// Low-degree gates with claimed sum zero.
    Gates(zerocheck::Gates<'a>),
    /// One table and one query column.
    Lookup,
}

impl Statement<'_> {
    fn shape(self, n: u8) -> Result<Shape> {
        let n = usize::from(n);
        if !(1..=MAX_N).contains(&n) {
            return Err(Error::Shape);
        }
        Ok(match self {
            Self::Product(d @ (2 | 3 | 4 | 6 | 8), _) => sumcheck::shape(n, d.into()),
            Self::Product(..) => return Err(Error::Shape),
            Self::Gates(g) => sumcheck::shape(n, g.degree()),
            Self::Lookup => logup::shape(n),
        })
    }
    /// Reserved base-field slots in the witness, before WHIR expansion.
    ///
    /// # Errors
    /// Rejects unsupported dimensions or product degrees.
    pub fn mask_len(self, n: u8, mode: WrapMode) -> Result<usize> {
        let len = self.shape(n)?.len();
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
        weights: &'a mut [Ef],
    ) -> Result<Batch<'a, H::Digest>> {
        let offset32 = u32::try_from(offset).map_err(|_| Error::Shape)?;
        if reductions.is_empty()
            || reductions.len() > MAX_COLUMNS
            || (mode == WrapMode::NonZk && offset != 0)
        {
            return Err(Error::Shape);
        }
        let mut t = H::session(mode as u8, Default::default(), b"gkr/batch/v2")?;
        t.absorb(b"offset", 0, &offset32.to_be_bytes())?;
        let mut len = 0;
        for (i, r) in reductions.iter().enumerate() {
            if r.mask.is_some() != (mode == WrapMode::Zk) {
                return Err(Error::Shape);
            }
            len += r.mask.as_ref().map_or(0, DeferredMask::slots);
            t.absorb_digest(b"reduction", small(i), &r.context)?;
        }
        if weights.len() != len || offset.checked_add(len).is_none_or(|end| end > 1 << MAX_N) {
            return Err(Error::Shape);
        }
        let linear = if mode == WrapMode::Zk {
            let eta = t.challenge_field(b"mask-merge", 0)?;
            if eta == Ef::ZERO {
                return Err(Error::Challenge);
            }
            let mut power = Ef::ONE;
            let mut value = Ef::ZERO;
            let mut rest = &mut weights[..];
            for r in reductions {
                let m = r.mask.as_ref().ok_or(Error::Shape)?;
                let (block, tail) = rest.split_at_mut(m.slots());
                m.expand(power, block)?;
                rest = tail;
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
