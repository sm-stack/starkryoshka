//! Bounded verification without heap allocation.
use super::{
    Backend, Coins, Ef, Error, Fp, MAX_BLOCK, MAX_FINAL, MAX_N, MAX_Q, MAX_TERMS, Queries, Result,
    SETUP, Statement, WhirParams, horner, interpolate, ood, round, sumcheck, tree_id,
};
use core::marker::PhantomData;

pub struct Reader<'a>(pub(super) &'a [u8]);
impl<'a> Reader<'a> {
    fn initialize<H: Backend>(
        &mut self,
        params: WhirParams,
        statement: Statement<H::Digest>,
        frontier: Option<&[H::Digest]>,
        direct: Option<(Ef, Ef)>,
    ) -> Result<super::Start<H>> {
        let fixed = if params.batch_size == 2 && statement.linear.is_some() {
            Some(self.field()?)
        } else {
            None
        };
        let st = super::initialize::<H>(params, statement, fixed, direct)?;
        if frontier.is_some() != (params.frontier_depth == 9) {
            return Err(Error::Params);
        }
        if let Some(nodes) = frontier {
            H::frontier(nodes, &statement.setup_root)?;
        }
        Ok(st)
    }
    pub(super) fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (bytes, tail) = self.0.split_at_checked(n).ok_or(Error::Encoding)?;
        self.0 = tail;
        Ok(bytes)
    }
    pub(super) fn word<const N: usize>(&mut self) -> Result<[u8; N]> {
        self.take(N)?.try_into().map_err(|_| Error::Encoding)
    }
    pub(super) fn base(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(&self.word()?).ok_or(Error::Encoding)
    }
    pub(super) fn field(&mut self) -> Result<Ef> {
        Ef::from_be_bytes(&self.word()?).ok_or(Error::Encoding)
    }
    pub(super) fn folds<H: Backend>(
        &mut self,
        st: &mut super::Start<H>,
        begin: usize,
        coins: &mut [Ef],
        zk: bool,
    ) -> Result<()> {
        for (j, coin) in coins.iter_mut().enumerate() {
            *coin = sumcheck(
                &mut st.t,
                round(begin + j),
                [self.field()?, self.field()?],
                &mut st.claim,
                zk,
            )?;
        }
        Ok(())
    }
    fn setup<H: Backend>(
        &mut self,
        p: WhirParams,
        s: Statement<H::Digest>,
        i: usize,
        width: usize,
        q: &Queries,
        frontier: Option<&[H::Digest]>,
    ) -> Result<Option<[&'a [u8]; MAX_Q]>> {
        Ok(if i == 0 && p.batch_size == 2 {
            Some(self.opening::<H>(
                Tree {
                    id: SETUP,
                    height: p.height(i),
                    width,
                    root: s.setup_root,
                    stop: p.frontier_depth.into(),
                },
                q.indices(),
                frontier,
            )?)
        } else {
            None
        })
    }
    fn opening<H: Backend>(
        &mut self,
        tree: Tree<H::Digest>,
        indices: &[u64],
        frontier: Option<&[H::Digest]>,
    ) -> Result<[&'a [u8]; MAX_Q]> {
        let mut payloads = [&[][..]; MAX_Q];
        let opened = &mut payloads[..indices.len()];
        for payload in &mut *opened {
            *payload = self.take(tree.width * if matches!(tree.id, 0 | SETUP) { 8 } else { 24 })?;
        }
        H::authenticate(self, tree, indices, opened, frontier)?;
        Ok(payloads)
    }
}
#[derive(Clone, Copy)]
pub struct Tree<D> {
    pub(super) id: u8,
    pub(super) height: u32,
    pub(super) stop: u32,
    pub(super) width: usize,
    pub(super) root: D,
}

// Derive the two roots from their order-2^32 ancestors. A four-bit
// window table is shared by all draws. The complement gives the inverse
// since omega^(2^height) is the width-th root.
pub(super) struct Coset {
    windows: [[Fp; 16]; 8],
    complement: Fp,
    twiddles: [Fp; MAX_BLOCK / 2],
    normalize: Fp,
}
impl Coset {
    pub(super) fn new(p: WhirParams, i: usize) -> Result<Self> {
        let height = p.height(i);
        let domain = p.domain(i);
        let mut omega = super::root(domain)?;
        let inverse = Fp::inv_two_adic_root_of_unity(p.k(i)).map_err(|_| Error::Params)?;
        let mut twiddles = [Fp::ONE; MAX_BLOCK / 2];
        for j in 1..1 << (p.k(i) - 1) {
            twiddles[j] = twiddles[j - 1] * inverse;
        }
        let complement = omega * inverse * Fp::COSET_SHIFT.inv().ok_or(Error::Params)?;
        let mut windows = [[Fp::ONE; 16]; 8];
        for table in &mut windows[..height.div_ceil(4) as usize] {
            table[1] = omega;
            for j in 2..16 {
                table[j] = table[j - 1] * omega;
            }
            omega = table[15] * omega;
        }
        Ok(Self {
            windows,
            complement,
            twiddles,
            normalize: Fp::HALF.pow_u64(p.k(i).into()),
        })
    }
    pub(super) fn pair(&self, draw: u64, height: u32) -> (Fp, Fp) {
        let mut x = Fp::COSET_SHIFT;
        let mut inv = self.complement;
        let index = usize::try_from(draw).unwrap_or_default();
        let other = index ^ usize::try_from((1u64 << height) - 1).unwrap_or_default();
        for (i, table) in self.windows[..height.div_ceil(4) as usize]
            .iter()
            .enumerate()
        {
            x *= table[(index >> (4 * i)) & 15];
            inv *= table[(other >> (4 * i)) & 15];
        }
        (x, inv)
    }
    pub(super) fn read_fold(
        &self,
        leaf_bytes: &[u8],
        setup: Option<&[u8]>,
        alpha: Ef,
        mut inverse: Fp,
        coins: &[Ef],
    ) -> Result<Ef> {
        let width = 1 << coins.len();
        let mut buf = [Ef::ZERO; MAX_BLOCK];
        let mut leaf = Reader(leaf_bytes);
        for v in &mut buf[..width] {
            *v = if leaf_bytes.len() == width * 8 {
                Ef::from_base(leaf.base()?)
            } else {
                leaf.field()?
            };
        }
        if let Some(payload) = setup {
            let mut fixed = Reader(payload);
            for v in &mut buf[..width] {
                *v += alpha * fixed.base()?;
            }
        }
        // Pair f(z), f(-z). The next table evaluates (1-r) even + r odd at z².
        // Share inverse twiddles across the entire query batch.
        let mut half = width / 2;
        for (i, &r) in coins.iter().enumerate() {
            let left = Ef::ONE - r;
            let right = r * inverse;
            for j in 0..half {
                let a = buf[j];
                let b = buf[j + half];
                buf[j] = left * (a + b)
                    + (if j == 0 {
                        right
                    } else {
                        right * self.twiddles[j << i]
                    }) * (a - b);
            }
            if half > 1 {
                inverse = inverse.square();
            }
            half /= 2;
        }
        Ok(buf[0] * self.normalize)
    }
}

pub(super) fn sibling_count(indices: &[u64], height: u32, stop: u32) -> usize {
    let mut total = 0;
    let mut children = indices.len();
    for d in 1..=height - stop {
        let parents = 1 + indices
            .windows(2)
            .filter(|w| w[0] >> d != w[1] >> d)
            .count();
        total += 2 * parents - children;
        children = parents;
    }
    total
}
#[derive(Clone, Copy, Default)]
struct Term {
    point: Ef,
    weight: Ef,
    start: usize,
}
impl Term {
    fn evaluate(self, r: &[Ef], final_poly: &[Ef]) -> Ef {
        let mut x = self.point;
        let mut w = self.weight;
        for &v in &r[self.start..] {
            w *= interpolate(Ef::ONE, x, v);
            x = x.square();
        }
        w * if final_poly.len() == 1 {
            final_poly[0]
        } else {
            horner(final_poly, x)
        }
    }
}

// At most eight high bits remain. Boolean column coordinates select
// a single subcube, including all the fixed padding addresses.
fn multilinear(values: &[Ef], point: &[Ef]) -> Ef {
    let Some((&last, low)) = point.split_last() else {
        return values[0];
    };
    let (left, right) = values.split_at(values.len() / 2);
    if last == Ef::ZERO {
        return multilinear(left, low);
    }
    if last == Ef::ONE {
        return multilinear(right, low);
    }
    interpolate(multilinear(left, low), multilinear(right, low), last)
}

fn segment(w: &[Ef], pos: usize, r: &[Ef], leaf: &mut impl FnMut(Ef) -> Ef) -> Ef {
    if w.is_empty() {
        return Ef::ZERO;
    }
    let Some((&last, low)) = r.split_last() else {
        return leaf(w[0]);
    };
    let mid = 1usize << low.len();
    let (a, b) = w.split_at(mid.saturating_sub(pos).min(w.len()));
    interpolate(
        segment(a, pos, low, leaf),
        segment(b, pos.saturating_sub(mid), low, leaf),
        last,
    )
}

// Consecutive mini-circuit claims share prefixes. Reuse both equality
// products and evaluate Boolean suffixes without general interpolation.
fn point_weight<D: Copy>(p: WhirParams, s: Statement<D>, beta: Ef, coins: &[Ef]) -> Ef {
    let low = &coins[usize::from(p.zk())..];
    let mut scaled = [Ef::ZERO; MAX_N];
    if p.zk() {
        let mut factor = Ef::BASE_GENERATOR;
        for (dst, &r) in scaled.iter_mut().zip(low) {
            *dst = r * factor;
            factor = factor.square();
        }
    }
    let mut normal = [Ef::ONE; MAX_N + 1];
    let mut private = normal;
    let mut prev: &[Ef] = &[];
    let mut total = Ef::ZERO;
    for c in s.claims.iter().rev() {
        let skip = c.point.iter().zip(prev).take_while(|(a, b)| a == b).count();
        for (j, (&z, &r)) in c.point.iter().zip(low).enumerate().skip(skip) {
            let factor = |right| {
                if z == Ef::ZERO {
                    Ef::ONE - r
                } else if z == Ef::ONE {
                    right
                } else {
                    interpolate(Ef::ONE - r, right, z)
                }
            };
            normal[j + 1] = normal[j] * factor(r);
            if p.zk() {
                private[j + 1] = private[j] * factor(scaled[j]);
            }
        }
        prev = c.point;
        let n = low.len();
        total = total * beta
            + if p.zk() {
                interpolate(normal[n], -private[n], coins[0])
            } else {
                normal[n]
            };
    }
    total
}

fn initial_inner<D: Copy>(
    params: WhirParams,
    statement: Statement<D>,
    beta: Ef,
    coins: &[Ef],
    poly: &[Ef],
) -> Ef {
    let mut total = Ef::ZERO;
    if let Some(l) = statement.linear {
        // Fold each contiguous low-bit block once, sharing the prefix
        // products across its entries and applying the private lift at leaves.
        let low = &coins[usize::from(params.zk())..];
        let mut factor = if params.zk() {
            Ef::BASE_GENERATOR.pow_u64(l.offset as u64) * coins[0]
        } else {
            Ef::ZERO
        };
        let mut weights = l.weights;
        let mut offset = l.offset;
        while !weights.is_empty() {
            let block = 1usize << low.len();
            let pos = offset % block;
            let take = (block - pos).min(weights.len());
            let mut leaf = |w: Ef| {
                if !params.zk() {
                    return w;
                }
                let v = w * (Ef::ONE - coins[0] - factor);
                factor *= Fp::PRIMITIVE_ROOT;
                v
            };
            total += poly[offset / block] * segment(&weights[..take], pos, low, &mut leaf);
            weights = &weights[take..];
            offset += take;
        }
    }
    if poly.len() == 1 {
        return total * beta.pow_u64(statement.claims.len() as u64)
            + poly[0] * point_weight(params, statement, beta, coins);
    }
    // Factor the low-coordinate equality polynomial out of the final
    // inner product. High coordinates evaluate the residual multilinear
    // table directly. The private copy scales entry i by g^(i * 2^low).
    let low = &coins[usize::from(params.zk())..];
    let mut scaled = [Ef::ZERO; MAX_FINAL];
    if params.zk() {
        let stride = Ef::BASE_GENERATOR.pow_u64(1 << low.len());
        let mut power = Ef::ONE;
        for (slot, &v) in scaled.iter_mut().zip(poly) {
            *slot = v * power;
            power *= stride;
        }
    }
    for claim in statement.claims.iter().rev() {
        let (prefix, high) = claim.point.split_at(low.len());
        let mut normal = multilinear(poly, high);
        let mut private = if params.zk() {
            multilinear(&scaled[..poly.len()], high)
        } else {
            Ef::ZERO
        };
        let mut factor = Ef::BASE_GENERATOR;
        for (&z, &r) in prefix.iter().zip(low) {
            normal *= interpolate(Ef::ONE - z, z, r);
            if params.zk() {
                private *= interpolate(Ef::ONE - z, factor * z, r);
                factor = factor.square();
            }
        }
        let inner = if params.zk() {
            interpolate(normal, -private, coins[0])
        } else {
            normal
        };
        total = total * beta + inner;
    }
    total
}

fn mix(terms: &mut [Term], points: &[Ef], answers: &[Ef], start: usize, gamma: Ef) -> Ef {
    let mut power = gamma;
    let mut sum = Ef::ZERO;
    for ((term, &point), &value) in terms.iter_mut().zip(points).zip(answers) {
        *term = Term {
            point,
            weight: power,
            start,
        };
        sum += power * value;
        power *= gamma;
    }
    sum
}
fn terminal<H: Backend>(
    params: WhirParams,
    statement: Statement<H::Digest>,
    st: &super::Start<H>,
    coins: &[Ef],
    poly: &[Ef],
    terms: &[Term],
    projection: Option<Ef>,
) -> Result<()> {
    let mut check = initial_inner(params, statement, st.beta, coins, poly);
    if let Some(v) = projection {
        check += st.beta * v;
    }
    for term in terms {
        check += term.evaluate(coins, poly);
    }
    if check != st.claim {
        return Err(Error::Relation);
    }
    Ok(())
}
/// Terminal inner product of an algebraic statement with a constant final
/// table `v`, for recursive verifiers that receive the folding coins publicly.
#[must_use]
pub fn algebraic_inner(
    params: WhirParams,
    claims: &[super::Claim],
    linear: Option<super::LinearClaim>,
    beta: Ef,
    coins: &[Ef],
    v: Ef,
) -> Ef {
    let s = Statement {
        context: [0u8; 32],
        setup_root: [0; 32],
        witness_root: [0; 32],
        claims,
        linear,
    };
    initial_inner(params, s, beta, coins, &[v])
}
type Projection<'a> = dyn Fn(&[Ef], &[Ef]) -> Result<Ef> + 'a;
/// Stateless WHIR verifier with fixed-size work buffers.
pub struct WhirVerifier<H>(PhantomData<H>);
impl<H: Backend> WhirVerifier<H> {
    /// Decode and authenticate a compact proof. A supplied frontier is reconstructed
    /// against the trusted setup root before authenticating any shortened path.
    ///
    /// # Errors
    /// Rejects malformed statements, wire data, commitments or failed relations.
    pub fn verify(
        params: WhirParams,
        statement: Statement<H::Digest>,
        frontier: Option<&[H::Digest]>,
        proof: &[u8],
    ) -> Result<()> {
        Self::replay(params, statement, frontier, proof, None).map(drop)
    }

    /// Verify a context-derived linear opening with slot zero fixed to one.
    /// The callback evaluates the verifier's functional against the tensor
    /// product of low equality weights and the remaining coefficient table.
    /// # Errors
    /// Rejects invalid proofs, dimensions, projection or unsupported profiles.
    pub fn verify_direct(
        params: WhirParams,
        context: H::Digest,
        root: H::Digest,
        value: Ef,
        proof: &[u8],
        project: impl Fn(&[Ef], &[Ef]) -> Result<Ef>,
    ) -> Result<()> {
        Self::verify_direct_prefix(params, context, root, Ef::ONE, value, proof, None, project)
    }

    /// Verify a direct opening with a trusted terminal prefix length and a
    /// verifier-known value `first` of slot zero.
    /// The transcript and all polynomial identities use the zero-extended table.
    /// # Errors
    /// Rejects invalid prefix lengths and all ordinary direct verification failures.
    #[expect(clippy::too_many_arguments, reason = "mirrors the wire statement")]
    pub fn verify_direct_prefix(
        params: WhirParams,
        context: H::Digest,
        root: H::Digest,
        first: Ef,
        value: Ef,
        proof: &[u8],
        prefix: Option<usize>,
        project: impl Fn(&[Ef], &[Ef]) -> Result<Ef>,
    ) -> Result<()> {
        params.validate_suite(H::ALGEBRAIC)?;
        let point = [Ef::ZERO; MAX_N];
        let claims = [super::Claim {
            point: &point[..params.log_degree as usize],
            value: first,
            setup: Ef::ZERO,
        }];
        let s = Statement {
            context,
            witness_root: root,
            setup_root: H::Digest::default(),
            linear: None,
            claims: &claims,
        };
        Self::replay(
            params,
            s,
            None,
            proof,
            Some((value, Ef::ZERO, &project, prefix)),
        )
        .map(drop)
    }

    /// Verify a shared direct linear opening on two committed base tables (`witness_root` and
    /// `setup_root`, `batch_size == 2`, `NonZk`) in one WHIR proof.
    ///
    /// # Errors
    /// Rejects non-dual/private parameters, invalid commitments, or failed polynomial relations.
    #[expect(clippy::too_many_arguments, reason = "mirrors the dual wire statement")]
    pub fn verify_direct_dual(
        params: WhirParams,
        context: H::Digest,
        witness_root: H::Digest,
        setup_root: H::Digest,
        first_witness: Ef,
        first_setup: Ef,
        value_witness: Ef,
        value_setup: Ef,
        proof: &[u8],
        project: impl Fn(&[Ef], &[Ef]) -> Result<Ef>,
    ) -> Result<()> {
        Self::verify_direct_dual_state(
            params,
            context,
            witness_root,
            setup_root,
            first_witness,
            first_setup,
            value_witness,
            value_setup,
            proof,
            project,
        )
        .map(drop)
    }

    /// As [`Self::verify_direct_dual`], returning the final capacity for
    /// a domain-separated continuation in an enclosing protocol.
    ///
    /// # Errors
    /// Rejects every failure of the dual verification before exporting state.
    #[expect(clippy::too_many_arguments, reason = "mirrors the dual wire statement")]
    pub fn verify_direct_dual_state(
        params: WhirParams,
        context: H::Digest,
        witness_root: H::Digest,
        setup_root: H::Digest,
        first_witness: Ef,
        first_setup: Ef,
        value_witness: Ef,
        value_setup: Ef,
        proof: &[u8],
        project: impl Fn(&[Ef], &[Ef]) -> Result<Ef>,
    ) -> Result<H::Digest> {
        params.validate_suite(H::ALGEBRAIC)?;
        if params.batch_size != 2 {
            return Err(Error::Params);
        }
        let point = [Ef::ZERO; MAX_N];
        let claims = [super::Claim {
            point: &point[..params.log_degree as usize],
            value: first_witness,
            setup: first_setup,
        }];
        let s = Statement {
            context,
            witness_root,
            setup_root,
            linear: None,
            claims: &claims,
        };
        Self::replay(
            params,
            s,
            None,
            proof,
            Some((value_witness, value_setup, &project, None)),
        )
    }
    #[expect(
        clippy::too_many_lines,
        reason = "keep transcript state transitions in wire order"
    )]
    fn replay(
        params: WhirParams,
        statement: Statement<H::Digest>,
        frontier: Option<&[H::Digest]>,
        proof: &[u8],
        direct: Option<(Ef, Ef, &Projection, Option<usize>)>,
    ) -> Result<H::Digest> {
        let mut input = Reader(proof);
        let mut st = input.initialize::<H>(
            params,
            statement,
            frontier,
            direct.map(|(vw, vs, _, _)| (vw, vs)),
        )?;
        let mut root = statement.witness_root;
        let mut coins = [Ef::ZERO; MAX_N];
        let mut used = 0;
        let mut terms = [Term::default(); MAX_TERMS];
        let mut nterms = 0;
        let mut final_poly = [Ef::ZERO; MAX_FINAL];
        for i in 0..params.rounds() {
            let begin = used;
            used += params.k(i) as usize;
            input.folds(&mut st, begin, &mut coins[begin..used], params.zk())?;
            let final_round = i + 1 == params.rounds();
            let degree = params.n() - round(used);
            let mut next = H::Digest::default();
            let mut points = [Ef::ZERO; MAX_Q + 1];
            let mut answers = points;
            if final_round {
                let poly = &mut final_poly[..1 << degree];
                let len = direct.and_then(|d| d.3).unwrap_or(poly.len());
                if len == 0 || len > poly.len() {
                    return Err(Error::Params);
                }
                for value in &mut poly[..len] {
                    *value = input.field()?;
                }
                st.t.absorb_fields(b"closing", round(i), poly)?;
                if !H::ALGEBRAIC {
                    terminal(
                        params,
                        statement,
                        &st,
                        &coins[..used],
                        poly,
                        &terms[..nterms],
                        direct
                            .map(|(_, _, f, _)| f(&coins[..used], poly))
                            .transpose()?,
                    )?;
                }
            } else {
                next = H::read_root(&mut input)?;
                st.t.absorb_digest(b"root", round(i + 1), &next)?;
                points[0] = ood(&mut st.t, round(i + 1), degree, params.domain(i + 1))?;
                answers[0] = input.field()?;
                st.t.absorb_field(b"answer", round(i + 1), answers[0])?;
            }
            st.t.verify_grinding(
                round(i),
                params.grinding_bits_queries[i].into(),
                u64::from_be_bytes(input.word()?),
            )?;
            let queries = Queries::sample(&mut st.t, params, i)?;
            let width = 1 << params.k(i);
            let tree = Tree {
                id: tree_id(i),
                height: params.height(i),
                width,
                root,
                stop: 0,
            };
            let leaves = input.opening::<H>(tree, queries.indices(), None)?;
            let setup = input.setup::<H>(params, statement, i, width, &queries, frontier)?;
            let coset = Coset::new(params, i)?;
            for j in 0..queries.count {
                let pos = queries.position(j)?;
                let (x, inverse) = coset.pair(queries.draws[j], params.height(i));
                let value = coset.read_fold(
                    leaves[pos],
                    setup.as_ref().map(|a| a[pos]),
                    st.alpha,
                    inverse,
                    &coins[begin..used],
                )?;
                let point = Ef::from_base(x.pow_u64(width as u64));
                if !H::ALGEBRAIC
                    && final_round
                    && horner(&final_poly[..1 << degree], point) != value
                {
                    return Err(Error::Relation);
                }
                points[j + 1] = point;
                answers[j + 1] = value;
            }
            if !final_round || H::ALGEBRAIC {
                let first = usize::from(final_round);
                let len = queries.count + 1 - first;
                st.t.absorb_fields(b"shift", round(i), &answers[1..=queries.count])?;
                let gamma = st.t.challenge_field(b"gamma", round(i))?;
                st.claim += mix(
                    &mut terms[nterms..nterms + len],
                    &points[first..],
                    &answers[first..],
                    used,
                    gamma,
                );
                nterms += len;
            }
            root = next;
        }
        if H::ALGEBRAIC {
            let n = params.n() as usize;
            input.folds(&mut st, used, &mut coins[used..n], false)?;
            let v = multilinear(&final_poly[..1 << (n - used)], &coins[used..n]);
            terminal(
                params,
                statement,
                &st,
                &coins[..n],
                &[v],
                &terms[..nterms],
                direct
                    .map(|(_, _, f, _)| f(&coins[..n], &[v]))
                    .transpose()?,
            )?;
        }
        if !input.0.is_empty() {
            return Err(Error::Encoding);
        }
        Ok(st.t.state())
    }
}
