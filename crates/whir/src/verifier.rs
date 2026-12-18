//! Bounded verification without heap allocation.
use super::{
    Backend, Coins, Error, Fp, MAX_BLOCK, MAX_FINAL, MAX_M, MAX_N, MAX_Q, Queries, Result, SETUP,
    Statement, WhirParams, base_point, fold_coset, horner, interpolate, ood, round, start,
    sumcheck, tree_id,
};
use core::marker::PhantomData;

pub struct Reader<'a>(pub(super) &'a [u8]);
impl<'a> Reader<'a> {
    fn initialize<H: Backend>(
        &mut self,
        params: WhirParams,
        statement: Statement<H::Digest>,
        frontier: Option<&[H::Digest]>,
    ) -> Result<super::Start<H>> {
        let fixed = if params.batch_size == 2 && statement.linear.is_some() {
            Some(self.field()?)
        } else {
            None
        };
        let st = start::<H>(params, statement, fixed)?;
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
    pub(super) fn field(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(&self.word()?).ok_or(Error::Encoding)
    }
    pub(super) fn folds<H: Backend>(
        &mut self,
        st: &mut super::Start<H>,
        begin: usize,
        coins: &mut [Fp],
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
            *payload = self.take(tree.width * 24)?;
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

fn read_fold(
    leaf_bytes: &[u8],
    setup: Option<&[u8]>,
    alpha: Fp,
    x: Fp,
    coins: &[Fp],
) -> Result<Fp> {
    let width = 1 << coins.len();
    let mut buf = [Fp::ZERO; MAX_BLOCK];
    let mut leaf = Reader(leaf_bytes);
    for v in &mut buf[..width] {
        *v = leaf.field()?;
    }
    if let Some(payload) = setup {
        let mut fixed = Reader(payload);
        for v in &mut buf[..width] {
            *v += alpha * fixed.field()?;
        }
    }
    fold_coset(&mut buf[..width], x, coins)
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
    point: Fp,
    weight: Fp,
    start: usize,
}
impl Term {
    fn evaluate(self, r: &[Fp], final_poly: &[Fp]) -> Fp {
        let mut x = self.point;
        let mut w = self.weight;
        for &v in &r[self.start..] {
            w *= interpolate(Fp::ONE, x, v);
            x = x.square();
        }
        w * horner(final_poly, x)
    }
}

// At most eight high bits remain. Boolean column coordinates select
// a single subcube, including all the fixed padding addresses.
fn multilinear(values: &[Fp], point: &[Fp]) -> Fp {
    let Some((&last, low)) = point.split_last() else {
        return values[0];
    };
    let (left, right) = values.split_at(values.len() / 2);
    if last == Fp::ZERO {
        return multilinear(left, low);
    }
    if last == Fp::ONE {
        return multilinear(right, low);
    }
    interpolate(multilinear(left, low), multilinear(right, low), last)
}

fn initial_inner<D: Copy>(
    params: WhirParams,
    statement: Statement<D>,
    beta: Fp,
    coins: &[Fp],
    poly: &[Fp],
) -> Fp {
    let mut total = Fp::ZERO;
    if let Some(l) = statement.linear {
        let mut factor = Fp::PRIMITIVE_ROOT.pow_u64(l.offset as u64);
        for (mut i, &w) in (l.offset..).zip(l.weights) {
            let mut v = w;
            if params.zk() {
                v *= interpolate(Fp::ONE, -factor, coins[0]);
                factor *= Fp::PRIMITIVE_ROOT;
            }
            for &r in &coins[usize::from(params.zk())..] {
                v *= if i & 1 == 0 { Fp::ONE - r } else { r };
                i >>= 1;
            }
            total += v * poly[i];
        }
    }
    // Factor the low-coordinate equality polynomial out of the final
    // inner product. High coordinates evaluate the residual multilinear
    // table directly. The private copy scales entry i by g^(i * 2^low).
    let low = &coins[usize::from(params.zk())..];
    let mut scaled = [Fp::ZERO; MAX_FINAL];
    if params.zk() {
        let stride = Fp::PRIMITIVE_ROOT.pow_u64(1 << low.len());
        let mut power = Fp::ONE;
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
            Fp::ZERO
        };
        let mut factor = Fp::PRIMITIVE_ROOT;
        for (&z, &r) in prefix.iter().zip(low) {
            normal *= interpolate(Fp::ONE - z, z, r);
            if params.zk() {
                private *= interpolate(Fp::ONE - z, factor * z, r);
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

fn terminal<H: Backend>(
    params: WhirParams,
    statement: Statement<H::Digest>,
    st: &super::Start<H>,
    coins: &[Fp],
    poly: &[Fp],
    terms: &[Term],
) -> Result<()> {
    let mut check = initial_inner(params, statement, st.beta, coins, poly);
    for term in terms {
        check += term.evaluate(coins, poly);
    }
    if check != st.claim {
        return Err(Error::Relation);
    }
    Ok(())
}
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
        let mut input = Reader(proof);
        let mut st = input.initialize::<H>(params, statement, frontier)?;
        let mut root = statement.witness_root;
        let mut coins = [Fp::ZERO; MAX_N];
        let mut used = 0;
        let mut terms = [Term::default(); MAX_M * (MAX_Q + 1)];
        let mut nterms = 0;
        let mut final_poly = [Fp::ZERO; MAX_FINAL];
        for i in 0..params.rounds() {
            let begin = used;
            used += params.k(i) as usize;
            input.folds(&mut st, begin, &mut coins[begin..used], params.zk())?;
            let final_round = i + 1 == params.rounds();
            let degree = params.n() - round(used);
            let mut next = H::Digest::default();
            let mut points = [Fp::ZERO; MAX_Q + 1];
            let mut answers = points;
            if final_round {
                let poly = &mut final_poly[..1 << degree];
                for value in &mut *poly {
                    *value = input.field()?;
                }
                st.t.absorb_fields(b"final", round(i), poly)?;
                terminal(
                    params,
                    statement,
                    &st,
                    &coins[..used],
                    poly,
                    &terms[..nterms],
                )?;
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
            for j in 0..queries.count {
                let pos = queries.position(j)?;
                let x = base_point(params, i, queries.draws[j])?;
                let value = read_fold(
                    leaves[pos],
                    setup.as_ref().map(|a| a[pos]),
                    st.alpha,
                    x,
                    &coins[begin..used],
                )?;
                let point = x.pow_u64(width as u64);
                if final_round && horner(&final_poly[..1 << degree], point) != value {
                    return Err(Error::Relation);
                }
                points[j + 1] = point;
                answers[j + 1] = value;
            }
            if !final_round {
                st.t.absorb_fields(b"shift", round(i), &answers[1..=queries.count])?;
                let gamma = st.t.challenge_field(b"gamma", round(i))?;
                let mut power = gamma;
                for j in 0..=queries.count {
                    terms[nterms] = Term {
                        point: points[j],
                        weight: power,
                        start: used,
                    };
                    nterms += 1;
                    st.claim += power * answers[j];
                    power *= gamma;
                }
            }
            root = next;
        }
        if !input.0.is_empty() {
            return Err(Error::Encoding);
        }
        Ok(())
    }
}
