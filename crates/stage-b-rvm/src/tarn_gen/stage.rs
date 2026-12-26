//! [`crate::air::evaluate`] and [`crate::select::evaluate`] over any
//! [`Arith`], statement for statement, for the generated Tarn code. The
//! tests check them against the originals at random points.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "the notation of the originals"
)]
use crate::{
    N,
    layout::{
        A, ACC, B, B0, B1, CARRY, CLAIM, CLAIM_IN, CLAIM_OUT, COIN, COLS, DIGITS, F1, F2, F3, F4,
        F5, F6, F7, FA, FB, INV, INVERSE, K, LAMBDA, LEAF_BLOCKS, LEAF_CAP, LEVELS, NDIGITS, NEXT,
        NEXT_COINS, NODE, NODES, NY, OUT, PARTIAL, POW, PRODUCT, REM, RHO, ROW_LOG, ROWS, S_IN,
        SHIFT, SPLIT, TA, TB, TERM, Tree, VALUE, WIDTH, X, X4, X16, XC, XQ, Y, omega, sel,
        selectors,
    },
};
use starkryoshka_circuit_dsl::stage_b::air::{U, U2, full_key, partial_key, twiddle};
use starkryoshka_field::{Fp, poseidon2_keys::DIAG_16};
use starkryoshka_rvm::air::Arith;

fn add<A: Arith>(a: &mut A, x: A::V, y: A::V) -> A::V {
    a.sum(&[x, y])
}

fn pow<A: Arith>(a: &mut A, x: A::V, n: u64) -> A::V {
    let mut y = a.one();
    let mut b = x;
    let mut n = n;
    while n > 0 {
        if n & 1 == 1 {
            y = a.mul(y, b);
        }
        n >>= 1;
        if n > 0 {
            b = a.mul(b, b);
        }
    }
    y
}

/// `v0 + u v1 + u^2 v2`.
pub(crate) fn triple<A: Arith>(a: &mut A, v: &[A::V]) -> A::V {
    let (u, u2) = (a.constant(U), a.constant(U2));
    a.dot(&[(u, v[1]), (u2, v[2])], v[0])
}

fn external<A: Arith>(a: &mut A, state: &mut [A::V; 16]) {
    for i in 0..4 {
        let [x, y, z, w] = [
            state[4 * i],
            state[4 * i + 1],
            state[4 * i + 2],
            state[4 * i + 3],
        ];
        let ab = add(a, x, y);
        let cd = add(a, z, w);
        let sum = add(a, ab, cd);
        state[4 * i] = a.sum(&[sum, y, ab]);
        state[4 * i + 1] = a.sum(&[sum, y, z, z]);
        state[4 * i + 2] = a.sum(&[sum, w, cd]);
        state[4 * i + 3] = a.sum(&[sum, w, x, x]);
    }
    for j in 0..4 {
        let sum = a.sum(&[state[j], state[j + 4], state[j + 8], state[j + 12]]);
        for k in 0..4 {
            state[j + 4 * k] = add(a, state[j + 4 * k], sum);
        }
    }
}

fn internal<A: Arith>(a: &mut A, state: &mut [A::V; 16]) {
    let sum = a.sum(state);
    for (x, &d) in state.iter_mut().zip(&DIAG_16) {
        let d = a.base(d);
        *x = a.fma(*x, d, sum);
    }
}

fn full<A: Arith>(a: &mut A, state: &[A::V], r: usize) -> [A::V; 16] {
    let mut s: [A::V; 16] = core::array::from_fn(|l| state[l]);
    for l in 0..16 {
        s[l] = a.seventh(s[l], full_key(r, l));
    }
    external(a, &mut s);
    s
}

fn fold<A: Arith>(a: &mut A, leaf: &mut [A::V; WIDTH], xs: &[A::V; 5], coins: &[A::V]) -> A::V {
    let k = coins.len();
    let tw: [Fp; 16] = core::array::from_fn(|j| twiddle(k, j));
    let one = a.one();
    let mut half = WIDTH / 2;
    for (i, &r) in coins.iter().enumerate() {
        let left = a.sub(one, r);
        let right = a.mul(r, xs[i]);
        for j in 0..half {
            let (x, y) = (leaf[j], leaf[j + half]);
            let t = if j == 0 {
                right
            } else {
                let w = a.base(tw[j << i]);
                a.mul(right, w)
            };
            let s = add(a, x, y);
            let d = a.sub(x, y);
            let zero = a.zero();
            leaf[j] = a.dot(&[(left, s), (t, d)], zero);
        }
        half /= 2;
    }
    let h = a.base(Fp::HALF.pow(k as u64));
    a.mul(leaf[0], h)
}

fn fold_half<A: Arith>(
    a: &mut A,
    lanes: &[A::V],
    half: usize,
    xs: &[A::V; 5],
    coins: &[A::V],
) -> A::V {
    let zero = a.zero();
    let mut leaf = [zero; WIDTH];
    for i in 0..WIDTH / 2 {
        leaf[16 * half + i] = triple(a, &lanes[3 * i..]);
    }
    fold(a, &mut leaf, xs, coins)
}

fn fold_base<A: Arith>(a: &mut A, lanes: &[A::V], xs: &[A::V; 5], coins: &[A::V]) -> A::V {
    let mut leaf: [A::V; WIDTH] = core::array::from_fn(|i| lanes[i]);
    fold(a, &mut leaf, xs, coins)
}

fn round<A: Arith>(a: &mut A, claim: A::V, m: &[A::V; 4], rho: A::V, r: A::V) -> A::V {
    let sum = a.sum(m);
    let mut h = a.fma(r, m[3], m[2]);
    h = a.fma(r, h, m[1]);
    h = a.fma(r, h, m[0]);
    let minus = a.base(Fp::MINUS_ONE);
    let neg = a.mul(minus, rho);
    a.dot(&[(neg, sum), (r, h)], claim)
}

fn combine<A: Arith>(a: &mut A, v: &[A::V; 8]) -> [A::V; 2] {
    let [n0, n1, n2, n3, d0, d1, d2, d3] = *v;
    let low = a.mul(d0, d1);
    let high = a.mul(d2, d3);
    let zero = a.zero();
    let x = a.dot(&[(n0, d1), (n1, d0)], zero);
    let y = a.dot(&[(n2, d3), (n3, d2)], zero);
    [a.dot(&[(x, high), (y, low)], zero), a.mul(low, high)]
}

fn descend<A: Arith>(a: &mut A, v: &[A::V; 8], u: [A::V; 2], lambda: A::V) -> A::V {
    let at = |a: &mut A, v: &[A::V]| {
        let d = a.sub(v[1], v[0]);
        let low = a.fma(u[0], d, v[0]);
        let d = a.sub(v[3], v[2]);
        let high = a.fma(u[0], d, v[2]);
        let d = a.sub(high, low);
        a.fma(u[1], d, low)
    };
    let x = at(a, &v[..4]);
    let y = at(a, &v[4..]);
    a.fma(lambda, y, x)
}

struct Acc<V> {
    alpha: V,
    total: V,
    group: V,
    count: u64,
}

impl<V: Copy> Acc<V> {
    fn push<A: Arith<V = V>>(&mut self, a: &mut A, e: V) {
        self.group = a.fma(self.group, self.alpha, e);
        self.count += 1;
    }
    fn close<A: Arith<V = V>>(&mut self, a: &mut A, selector: V) {
        let p = pow(a, self.alpha, self.count);
        let zero = a.zero();
        self.total = a.dot(&[(self.total, p), (selector, self.group)], zero);
        self.group = zero;
        self.count = 0;
    }
}

/// [`crate::air::evaluate`]: `roots` are base values.
#[expect(clippy::too_many_lines, reason = "one fixed constraint order")]
#[expect(clippy::too_many_arguments, reason = "the inputs of the original")]
pub(crate) fn evaluate<A: Arith>(
    a: &mut A,
    cur: &[A::V; COLS],
    next: &[A::V; NEXT.len()],
    shift: &[A::V; SHIFT.len()],
    s: &[A::V; sel::COUNT],
    coins: &[A::V; N],
    roots: &[[A::V; 4]; 2],
    alpha: A::V,
) -> A::V {
    let zero = a.zero();
    let one = a.one();
    let mut acc = Acc {
        alpha,
        total: zero,
        group: zero,
        count: 0,
    };
    let next_state: [A::V; 16] = core::array::from_fn(|l| next[l]);
    let mut s0: [A::V; 16] = core::array::from_fn(|l| cur[S_IN + l]);
    external(a, &mut s0);
    let mut state = s0;
    for (r, &t) in [F1, F2, F3].iter().enumerate() {
        let y = full(a, &state, r);
        for l in 0..16 {
            let e = a.sub(cur[t + l], y[l]);
            acc.push(a, e);
        }
        state = core::array::from_fn(|l| cur[t + l]);
    }
    let y = full(a, &state, 3);
    for l in 0..16 {
        let e = a.sub(next_state[l], y[l]);
        acc.push(a, e);
    }
    for l in 0..4 {
        let e = a.sub(next[16 + l], cur[S_IN + l]);
        acc.push(a, e);
    }
    acc.close(a, s[sel::P0]);
    let mut z: [A::V; 16] = core::array::from_fn(|l| cur[F4 + l]);
    for j in 0..22 {
        let p = cur[PARTIAL + j];
        let sb = a.seventh(z[0], partial_key(j));
        let e = a.sub(p, sb);
        acc.push(a, e);
        z[0] = p;
        internal(a, &mut z);
    }
    let y = full(a, &z, 4);
    for l in 0..16 {
        let e = a.sub(cur[F5 + l], y[l]);
        acc.push(a, e);
    }
    let y = full(a, &cur[F5..F5 + 16], 5);
    for l in 0..16 {
        let e = a.sub(next_state[l], y[l]);
        acc.push(a, e);
    }
    for l in 0..4 {
        let e = a.sub(next[16 + l], cur[CARRY + l]);
        acc.push(a, e);
    }
    acc.close(a, s[sel::P1]);
    let y = full(a, &cur[F6..F6 + 16], 6);
    for l in 0..16 {
        let e = a.sub(cur[F7 + l], y[l]);
        acc.push(a, e);
    }
    let y = full(a, &cur[F7..F7 + 16], 7);
    for l in 0..16 {
        let e = a.sub(cur[OUT + l], y[l]);
        acc.push(a, e);
    }
    acc.close(a, s[sel::P2]);
    for l in 12..16 {
        let e = a.sub(next_state[l], cur[OUT + l]);
        acc.push(a, e);
    }
    acc.close(a, s[sel::T]);
    let (fa, fb, b0, b1) = (cur[FA], cur[FB], cur[B0], cur[B1]);
    let fab = add(a, fa, fb);
    let fe = a.sub(one, fab);
    for f in [fa, fb, b0, b1] {
        let sq = a.mul(f, f);
        let e = a.sub(sq, f);
        acc.push(a, e);
    }
    let e = a.mul(fa, fb);
    acc.push(a, e);
    let nfa = a.sub(one, fa);
    let e = a.mul(nfa, cur[A]);
    acc.push(a, e);
    let e = a.mul(fe, cur[B]);
    acc.push(a, e);
    let e = a.mul(fe, cur[REM]);
    acc.push(a, e);
    for l in 12..16 {
        let d = a.sub(next_state[l], cur[OUT + l]);
        let e = a.mul(fa, d);
        acc.push(a, e);
    }
    let (n0, n1) = (a.sub(one, b0), a.sub(one, b1));
    let pick = [a.mul(n0, n1), a.mul(b0, n1), a.mul(n0, b1), a.mul(b0, b1)];
    let digest: [A::V; 4] = core::array::from_fn(|l| a.sum(&[cur[OUT + l], cur[CARRY + l]]));
    for l in 0..4 {
        let pairs: [(A::V, A::V); 4] = core::array::from_fn(|k| (pick[k], next_state[4 * k + l]));
        let mut child = a.dot(&pairs, zero);
        if l == 3 {
            let node = a.base(NODE);
            let t = a.mul(pick[3], node);
            child = a.sub(child, t);
        }
        let d = a.sub(digest[l], child);
        let e = a.mul(fb, d);
        acc.push(a, e);
    }
    let c01 = add(a, s[sel::C0], s[sel::C1]);
    acc.close(a, c01);
    for (tree, selector) in Tree::ALL.into_iter().zip([sel::C0, sel::C1]) {
        for l in 0..4 {
            let d = a.sub(digest[l], roots[tree.round()][l]);
            let e = a.mul(fe, d);
            acc.push(a, e);
        }
        acc.close(a, s[selector]);
    }
    let (sc, sn) = (s[sel::C], s[sel::N1]);
    let [rem1, a1, bb1, acc1, pow1, _] = *shift;
    let (av, bv, rem, x, pw) = (cur[A], cur[B], cur[REM], cur[ACC], cur[POW]);
    let absorb = LEAF_BLOCKS.map(|b| Fp::from_u64(b as u64 - 1));
    let levels = LEVELS.map(|l| Fp::from_u64(l as u64));
    let om = [omega(0), omega(1)];
    let transition = |a: &mut A, now: A::V, then: A::V, f: A::V, c: [Fp; 2]| {
        // sc (then - now + f - fe c0) - sn fe (c1 - c0)
        let c0 = a.base(c[0]);
        let t = a.mul(fe, c0);
        let d = a.sub(then, now);
        let d = add(a, d, f);
        let d = a.sub(d, t);
        let left = a.mul(sc, d);
        let c10 = a.base(c[1] - c[0]);
        let t = a.mul(fe, c10);
        let right = a.mul(sn, t);
        a.sub(left, right)
    };
    let e = transition(a, av, a1, fa, absorb);
    acc.push(a, e);
    let e = transition(a, bv, bb1, fb, levels);
    acc.push(a, e);
    let four = a.base(Fp::from_u64(4));
    let two = a.base(Fp::TWO);
    let t = a.dot(&[(four, rem1), (two, b1)], b0);
    let d = a.sub(rem, t);
    let e = a.mul(fb, d);
    let e = a.mul(sc, e);
    acc.push(a, e);
    let d = a.sub(rem1, rem);
    let e = a.mul(fa, d);
    let e = a.mul(sc, e);
    acc.push(a, e);
    let pow2 = a.mul(pw, pw);
    let pm1 = a.sub(pw, one);
    let f1 = a.fma(b0, pm1, one);
    let p2m1 = a.sub(pow2, one);
    let f2 = a.fma(b1, p2m1, one);
    let step = a.mul(x, f1);
    let step = a.mul(step, f2);
    let root = a.base(Fp::PRIMITIVE_ROOT);
    let minus = a.base(Fp::MINUS_ONE);
    let nfa = a.mul(minus, fa);
    let nfb = a.mul(minus, fb);
    let nfe = a.mul(minus, fe);
    let d = a.dot(&[(nfa, x), (nfb, step), (nfe, root)], acc1);
    let e = a.mul(sc, d);
    acc.push(a, e);
    let pow4 = a.mul(pow2, pow2);
    let o0 = a.base(om[0]);
    let d = a.dot(&[(nfa, pw), (nfb, pow4), (nfe, o0)], pow1);
    let left = a.mul(sc, d);
    let o10 = a.base(om[1] - om[0]);
    let t = a.mul(fe, o10);
    let right = a.mul(sn, t);
    let e = a.sub(left, right);
    acc.push(a, e);
    for l in 0..4 {
        let cap = a.base(LEAF_CAP[l]);
        let d = a.sub(next_state[12 + l], cap);
        let e = a.mul(fe, d);
        let e = a.mul(sc, e);
        acc.push(a, e);
    }
    acc.close(a, one);
    let xs: [A::V; 5] = core::array::from_fn(|i| cur[X + i]);
    for i in 0..4 {
        let sq = a.mul(xs[i], xs[i]);
        let e = a.sub(xs[i + 1], sq);
        acc.push(a, e);
    }
    let p = a.mul(xs[0], cur[XC]);
    let e = a.sub(p, one);
    acc.push(a, e);
    let f = a.sum(&[s[sel::F0], s[sel::FL], s[sel::FH]]);
    acc.close(a, f);
    let value = triple(a, &cur[VALUE..]);
    let f0 = fold_base(a, cur, &xs, &coins[..K]);
    let lo = fold_half(a, cur, 0, &xs, &coins[K..2 * K]);
    let hi = fold_half(a, cur, 1, &xs, &coins[K..2 * K]);
    let d0 = a.sub(value, f0);
    let dl = a.sub(value, lo);
    let dh = a.sub(value, hi);
    let e = a.dot(
        &[(s[sel::F0], d0), (s[sel::FL], dl), (s[sel::FH], dh)],
        zero,
    );
    acc.push(a, e);
    acc.close(a, one);
    let xq = cur[XQ];
    let x2 = a.mul(xq, xq);
    let x4 = a.mul(x2, x2);
    let e = a.sub(cur[X4], x4);
    acc.push(a, e);
    let y2 = a.mul(cur[X4], cur[X4]);
    let y4 = a.mul(y2, y2);
    let e = a.sub(cur[X16], y4);
    acc.push(a, e);
    let sq = a.mul(cur[X16], cur[X16]);
    let e = a.sub(cur[Y], sq);
    acc.push(a, e);
    for m in 0..NY - 1 {
        let sq = a.mul(cur[Y + m], cur[Y + m]);
        let e = a.sub(cur[Y + m + 1], sq);
        acc.push(a, e);
    }
    for i in 0..NDIGITS {
        let d = cur[DIGITS + i];
        let m1 = a.sub(d, one);
        let c2 = a.base(Fp::TWO);
        let m2 = a.sub(d, c2);
        let c3 = a.base(Fp::from_u64(3));
        let m3 = a.sub(d, c3);
        let e = a.mul(d, m1);
        let e = a.mul(e, m2);
        let e = a.mul(e, m3);
        acc.push(a, e);
    }
    let mut top = zero;
    for i in (16..NDIGITS).rev() {
        top = a.dot(&[(four, top)], cur[DIGITS + i]);
    }
    let max = a.base(Fp::from_u64(u64::from(u32::MAX)));
    let d = a.sub(top, max);
    let p = a.mul(cur[INV], d);
    let e = a.sub(p, one);
    acc.push(a, e);
    let ta = triple(a, &cur[TA..]);
    let tb = triple(a, &cur[TB..]);
    let term = triple(a, &cur[TERM..]);
    let p = a.mul(ta, tb);
    let e = a.sub(term, p);
    acc.push(a, e);
    let tq = add(a, s[sel::TQ0], s[sel::TQ1]);
    acc.close(a, tq);
    let [p0, p1] = factors(a, coins, |m| cur[Y + m]);
    let da0 = a.sub(ta, p0[0]);
    let da1 = a.sub(ta, p1[0]);
    let e = a.dot(&[(s[sel::TQ0], da0), (s[sel::TQ1], da1)], zero);
    acc.push(a, e);
    let db0 = a.sub(tb, p0[1]);
    let db1 = a.sub(tb, p1[1]);
    let e = a.dot(&[(s[sel::TQ0], db0), (s[sel::TQ1], db1)], zero);
    acc.push(a, e);
    acc.close(a, one);
    let message: [A::V; 4] = core::array::from_fn(|k| triple(a, &next_state[3 * k..]));
    let rho = triple(a, &cur[RHO..]);
    let coin = triple(a, &cur[COIN..]);
    let out = triple(a, &cur[OUT..]);
    let e = a.sub(coin, out);
    acc.push(a, e);
    let claim0 = triple(a, &cur[CLAIM..]);
    let r = triple(a, &shift[3..]);
    let claim = round(a, claim0, &message, rho, r);
    let sh = triple(a, shift);
    let e = a.sub(sh, claim);
    acc.push(a, e);
    acc.close(a, s[sel::GR]);
    let sum = a.sum(&message);
    let product = triple(a, &cur[PRODUCT..]);
    let p = a.mul(rho, sum);
    let e = a.sub(product, p);
    acc.push(a, e);
    acc.close(a, s[sel::ZR]);
    let nodes: [A::V; 8] = core::array::from_fn(|k| triple(a, &cur[NODES + 3 * k..]));
    let [u0, u1, lambda] = core::array::from_fn(|k| triple(a, &cur[NEXT_COINS + 3 * k..]));
    let [n, d] = combine(a, &nodes);
    let lam = triple(a, &cur[LAMBDA..]);
    let cin = triple(a, &cur[CLAIM_IN..]);
    let t = a.fma(lam, d, n);
    let e = a.sub(t, cin);
    acc.push(a, e);
    let inv = triple(a, &cur[INVERSE..]);
    let p = a.mul(d, inv);
    let e = a.sub(p, one);
    acc.push(a, e);
    let cout = triple(a, &cur[CLAIM_OUT..]);
    let ds = descend(a, &nodes, [u0, u1], lambda);
    let e = a.sub(cout, ds);
    acc.push(a, e);
    acc.close(a, s[sel::LR]);
    acc.total
}

fn factors<A: Arith>(a: &mut A, coins: &[A::V; N], y: impl Fn(usize) -> A::V) -> [[A::V; 2]; 2] {
    let one = a.one();
    let mut out = [[one; 2]; 2];
    for (r, start) in [(0, K), (1, 2 * K)] {
        for m in 0..N - start {
            let d = a.sub(y(m), one);
            let f = a.fma(coins[start + m], d, one);
            let slot = usize::from(m >= SPLIT[r]);
            out[r][slot] = a.mul(out[r][slot], f);
        }
    }
    out
}

fn prefix<A: Arith>(
    a: &mut A,
    r: &[A::V; ROW_LOG],
    table: &[[A::V; 3]; ROW_LOG + 1],
    x: usize,
    m: usize,
    res: usize,
) -> A::V {
    if x >= ROWS {
        return table[ROW_LOG][res];
    }
    let one = a.one();
    let mut total = a.zero();
    let mut fixed = one;
    for j in (0..ROW_LOG).rev() {
        let not = a.sub(one, r[j]);
        if x >> j & 1 == 1 {
            let high = (x >> (j + 1)) << (j + 1);
            let t = a.mul(fixed, not);
            total = a.fma(t, table[j][(res + m - high % m) % m], total);
            fixed = a.mul(fixed, r[j]);
        } else {
            fixed = a.mul(fixed, not);
        }
    }
    total
}

fn residues<A: Arith>(a: &mut A, r: &[A::V; ROW_LOG], m: usize) -> [[A::V; 3]; ROW_LOG + 1] {
    let zero = a.zero();
    let one = a.one();
    let mut t = [[zero; 3]; ROW_LOG + 1];
    t[0][0] = one;
    for j in 0..ROW_LOG {
        let bit = (1usize << j) % m;
        let not = a.sub(one, r[j]);
        for s in 0..m {
            let x = a.mul(not, t[j][s]);
            t[j + 1][s] = a.fma(r[j], t[j][(s + m - bit) % m], x);
        }
    }
    t
}

/// [`crate::select::evaluate`].
pub(crate) fn selectors_at<A: Arith>(a: &mut A, r: &[A::V; ROW_LOG]) -> [A::V; sel::COUNT] {
    let tables = [residues(a, r, 2), residues(a, r, 3)];
    selectors().map(|(start, step, count)| {
        let t = &tables[step - 2];
        let res = start % step;
        let hi = prefix(a, r, t, start + step * count, step, res);
        let lo = prefix(a, r, t, start, step, res);
        a.sub(hi, lo)
    })
}

#[cfg(test)]
mod tests {
    use super::{evaluate, selectors_at};
    use crate::{
        N,
        air::{self, Consts},
        layout::{COLS, NEXT, ROW_LOG, SHIFT},
        select,
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_rvm::air::Native;

    struct Rng(u64);
    impl Rng {
        fn base(&mut self) -> Fp {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            Fp::from_u64(self.0)
        }
        fn ext(&mut self) -> Ef {
            Ef([self.base(), self.base(), self.base()])
        }
    }

    /// The generic copies agree with the originals at random points, so
    /// they are the same polynomials up to a negligible chance.
    #[test]
    fn the_generic_air_and_selectors_match_the_originals() {
        let mut g = Rng(0x2545_f491_4f6c_dd1d);
        for _ in 0..8 {
            let point: [Ef; ROW_LOG] = core::array::from_fn(|_| g.ext());
            let s = select::evaluate(&point);
            assert_eq!(selectors_at(&mut Native, &point), s);
            let cur: [Ef; COLS] = core::array::from_fn(|_| g.ext());
            let next: [Ef; NEXT.len()] = core::array::from_fn(|_| g.ext());
            let shift: [Ef; SHIFT.len()] = core::array::from_fn(|_| g.ext());
            let coins: [Ef; N] = core::array::from_fn(|_| g.ext());
            let roots: [[Fp; 4]; 2] = core::array::from_fn(|_| core::array::from_fn(|_| g.base()));
            let alpha = g.ext();
            let want = air::evaluate(&cur, &next, &shift, &s, &Consts::new(coins, roots), alpha);
            let lifted = roots.map(|r| r.map(Ef::from_base));
            let got = evaluate(&mut Native, &cur, &next, &shift, &s, &coins, &lifted, alpha);
            assert_eq!(got, want);
        }
    }
}
