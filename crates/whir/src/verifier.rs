//! Bounded verification without heap allocation.
use super::{
    Digest, Error, Fp, Hasher, MAX_BLOCK, MAX_FINAL, MAX_M, MAX_N, MAX_Q, Queries, Result, SETUP,
    Statement, WhirParams, base_point, fold_coset, horner, interpolate, ood, round, start,
    sumcheck, tree_id,
};
use core::marker::PhantomData;
use starkryoshka_merkle::{ScratchNode, verify_multi_proof, verify_multi_proof_to_frontier};

pub(super) struct Reader<'a>(pub(super) &'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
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
    pub(super) fn folds<H: Hasher>(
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
    fn setup<H: Hasher>(
        &mut self,
        p: WhirParams,
        s: Statement,
        i: usize,
        width: usize,
        q: &Queries,
        frontier: Option<&[Digest]>,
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
    fn opening<H: Hasher>(
        &mut self,
        tree: Tree,
        indices: &[u64],
        frontier: Option<&[Digest]>,
    ) -> Result<[&'a [u8]; MAX_Q]> {
        let mut payloads = [&[][..]; MAX_Q];
        let opened = &mut payloads[..indices.len()];
        for payload in &mut *opened {
            *payload = self.take(tree.width * 24)?;
        }
        let count = sibling_count(indices, tree.height, tree.stop);
        let siblings = self.take(count * 32)?.as_chunks::<32>().0;
        let mut scratch = [ScratchNode::default(); MAX_Q];
        if let Some(nodes) = frontier {
            verify_multi_proof_to_frontier::<H, _>(
                tree.id,
                tree.height,
                tree.stop,
                |i| nodes.get(usize::try_from(i).ok()?).copied(),
                indices,
                opened,
                siblings,
                &mut scratch,
            )?;
        } else {
            verify_multi_proof::<H>(
                tree.id,
                tree.height,
                &tree.root,
                indices,
                opened,
                siblings,
                &mut scratch,
            )?;
        }
        Ok(payloads)
    }
}
#[derive(Clone, Copy)]
struct Tree {
    id: u8,
    height: u32,
    stop: u32,
    width: usize,
    root: Digest,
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

fn initial_inner(
    params: WhirParams,
    statement: Statement,
    beta: Fp,
    coins: &[Fp],
    poly: &[Fp],
) -> Fp {
    let mut total = Fp::ZERO;
    for claim in statement.claims.iter().rev() {
        let mut inner = Fp::ZERO;
        for (i, &coef) in poly.iter().enumerate() {
            let mut normal = Fp::ONE;
            let mut scaled = Fp::ONE;
            let mut factor = Fp::PRIMITIVE_ROOT;
            for (j, &z) in claim.point.iter().enumerate() {
                let bit = j + usize::from(params.zk());
                let bit_value = if bit < coins.len() {
                    coins[bit]
                } else if i >> (bit - coins.len()) & 1 == 0 {
                    Fp::ZERO
                } else {
                    Fp::ONE
                };
                normal *= interpolate(Fp::ONE - z, z, bit_value);
                if params.zk() {
                    scaled *= interpolate(Fp::ONE - z, factor * z, bit_value);
                    factor = factor.square();
                }
            }
            inner += coef
                * if params.zk() {
                    interpolate(normal, -scaled, coins[0])
                } else {
                    normal
                };
        }
        total = total * beta + inner;
    }
    total
}

fn terminal<H: Hasher>(
    params: WhirParams,
    statement: Statement,
    st: &super::Start<H>,
    coins: &[Fp],
    poly: &[Fp],
    terms: &[Term],
    linear: bool,
) -> Result<()> {
    let mut check = if linear {
        // Fold the sparse public weights against the final table. Private
        // coordinates project as (1, -10^i) on the first variable.
        let mut total = Fp::ZERO;
        let mut factor = Fp::ONE;
        for (mut i, &w) in statement.claims[0].point.iter().enumerate() {
            let mut v = w * interpolate(Fp::ONE, -factor, coins[0]);
            for &r in &coins[1..] {
                v *= if i & 1 == 0 { Fp::ONE - r } else { r };
                i >>= 1;
            }
            total += v * poly[i];
            factor *= Fp::PRIMITIVE_ROOT;
        }
        total
    } else {
        initial_inner(params, statement, st.beta, coins, poly)
    };
    for term in terms {
        check += term.evaluate(coins, poly);
    }
    if check != st.claim {
        return Err(Error::Relation);
    }
    Ok(())
}
/// Stateless WHIR verifier with fixed-size work buffers.
pub struct WhirVerifier<H: Hasher>(PhantomData<H>);
impl<H: Hasher> WhirVerifier<H> {
    /// Decode and authenticate a compact proof. A supplied frontier is reconstructed
    /// against the trusted setup root before authenticating any shortened path.
    ///
    /// # Errors
    /// Rejects malformed statements, wire data, commitments or failed relations.
    pub fn verify(
        params: WhirParams,
        statement: Statement,
        frontier: Option<&[Digest]>,
        proof: &[u8],
    ) -> Result<()> {
        Self::verify_inner(params, statement, frontier, proof, false)
    }
    /// Verify a private witness inner product with implicit trailing zero weights.
    ///
    /// # Errors
    /// Fails if the schedule, weights, proof or relation is invalid.
    pub fn verify_linear(
        params: WhirParams,
        context: Digest,
        witness_root: Digest,
        weights: &[Fp],
        value: Fp,
        proof: &[u8],
    ) -> Result<()> {
        let claims = [super::Claim {
            point: weights,
            value,
            setup: Fp::ZERO,
        }];
        Self::verify_inner(
            params,
            Statement {
                context,
                setup_root: [0; 32],
                witness_root,
                claims: &claims,
            },
            None,
            proof,
            true,
        )
    }
    fn verify_inner(
        params: WhirParams,
        statement: Statement,
        frontier: Option<&[Digest]>,
        proof: &[u8],
        linear: bool,
    ) -> Result<()> {
        let mut st = start::<H>(params, statement, linear)?;
        if frontier.is_some() != (params.frontier_depth == 9) {
            return Err(Error::Params);
        }
        if let Some(nodes) = frontier {
            starkryoshka_merkle::verify_frontier_root::<H>(SETUP, 9, nodes, &statement.setup_root)?;
        }
        let mut input = Reader(proof);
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
            let mut next = [0; 32];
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
                    linear,
                )?;
            } else {
                next = input.word()?;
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
