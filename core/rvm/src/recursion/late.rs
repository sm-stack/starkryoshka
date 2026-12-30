//! I-7 bridge for the four-table protocol. The registered key is fixed
//! when compiling the program. The public values hash varies per proof.
use super::{
    Arith, Circuit, DEGREE, Ef, MAIN_OPENINGS, ProofReader, PublicInputs, RvmError, Var,
    functional, horner, public_words, whir,
};
use crate::{
    proof::late::{Air, Early, Key, Lookup, Openings, Point, QUOTIENT, Relation, verify},
    registry,
};
use alloc::vec::Vec;

fn fixed(c: &mut Circuit, words: &[Ef]) -> Var {
    let first = c.absorb(words);
    for (i, &word) in words.iter().enumerate() {
        let value = c.constant(word);
        c.equal(value, first.at(i));
    }
    first
}

// Four extension cells fill the rate. The native message stops after
// lane 9 (tag) and StageATranscript::message clears lanes 10 and 11.
pub(crate) fn table(c: &mut Circuit, proof: &mut ProofReader, tag: u64) -> Var {
    let [x, y, z, w] = proof.digest();
    let first = proof.base();
    let t = Ef::from_u64(tag);
    let root = c.absorb(&[Ef([x, y, z]), Ef::from_base(w), Ef::from_base(first), t]);
    let expected = c.constant(t);
    c.equal(root.at(3), expected);
    root
}

fn lookup(c: &mut Circuit) -> Lookup<Var> {
    let beta = c.draw();
    let gamma = c.draw();
    Lookup::new(c, beta, gamma)
}

fn zerocheck(c: &mut Circuit, proof: &mut ProofReader, log: usize) -> (Vec<Var>, Var) {
    let mut claim = Var::ZERO;
    let mut point = Vec::with_capacity(log);
    let target: Vec<_> = (0..log).map(|_| c.draw()).collect();
    for rho in target {
        let message = c.absorb(&proof.fields(DEGREE));
        let cells: [Var; DEGREE] = core::array::from_fn(|i| message.at(i));
        let r = c.draw();
        let sum = c.sum(&cells);
        let value = horner(c, &cells, r);
        let minus = c.sub(Var::ZERO, rho);
        claim = c.dot(&[(minus, sum), (r, value)], claim);
        point.push(r);
    }
    (point, claim)
}

/// Build the generic bridge circuit for a trusted key. Passing `None`
/// compiles the same program with an empty witness for key generation.
///
/// # Errors
/// Refuses the wrong statement and malformed or invalid proof bytes.
pub fn bridge(
    air: &impl Air,
    key: &Key,
    public: PublicInputs,
    bytes: Option<&[u8]>,
) -> Result<(PublicInputs, Circuit), RvmError> {
    if let Some(bytes) = bytes {
        verify(air, key, public, bytes)?;
    }
    build_bridge(air, key, public, bytes)
}

/// Build a recursive witness from a freshly generated proof. The caller
/// must verify the final recursive proof before releasing it.
///
/// # Errors
/// Rejects mismatched statements and invalid encodings.
pub fn build_bridge(
    air: &impl Air,
    key: &Key,
    public: PublicInputs,
    bytes: Option<&[u8]>,
) -> Result<(PublicInputs, Circuit), RvmError> {
    let program = key.program(air)?;
    let vk = key.vk(air)?;
    if public.zkvm_id != air.zkvm_id() || public.program_vkey != vk {
        return Err(RvmError::Statement);
    }
    let mut proof = if let Some(bytes) = bytes {
        ProofReader::new(bytes)
    } else {
        ProofReader::blank()
    };
    let proof = &mut proof;
    let outer = PublicInputs {
        program_vkey: registry::step(&program, &vk),
        ..public
    };
    let mut circuit = Circuit::new(public_words(outer));
    let c = &mut circuit;
    let policy = air.schedule();
    // Both I-5 inputs belong to this fixed program. Constrain the outer
    // key to their precomputed step and the inner key to its trusted lanes.
    for (i, &word) in public_words(outer)[..5].iter().enumerate() {
        let expected = c.base(word);
        c.equal(expected, Var::public(i));
    }
    fixed(c, &program.map(Ef::from_base));
    let words = public_words(public);
    let head = c.absorb(&words.map(Ef::from_base));
    for (i, &word) in words.iter().enumerate() {
        let expected = if i < 5 { c.base(word) } else { Var::public(i) };
        c.equal(expected, head.at(i));
    }
    let main = table(c, proof, 1);
    let early = Early {
        bus: lookup(c),
        rho: c.draw(),
    };
    fixed(c, &[Ef::from_u64(2), Ef::from_u64(QUOTIENT as u64)]);
    let q = c.absorb(&proof.fields(QUOTIENT));
    let coords = [c.draw(), c.draw()];
    let point = Point::new(c, early, coords, &core::array::from_fn(|i| q.at(i)));
    let first = table(c, proof, 3);
    let bus = lookup(c);
    let second = table(c, proof, 4);
    let relation = Relation {
        point,
        bus,
        alpha: c.draw(),
        public: core::array::from_fn(|i| head.at(i)),
    };
    let (at, claim) = zerocheck(c, proof, policy.log_degree as usize - 6);
    let values = c.absorb(&proof.fields(4 * MAIN_OPENINGS));
    let open: Openings<Var> =
        core::array::from_fn(|i| core::array::from_fn(|j| values.at(MAIN_OPENINGS * i + j)));
    let eta = c.draw();
    let evaluated = air.evaluate(c, &open, &relation);
    c.equal(evaluated, claim);
    let mut squares = [eta; 7];
    for j in 1..7 {
        squares[j] = c.mul(squares[j - 1], squares[j - 1]);
    }
    let [x, y, z, w] = key.fixed.0;
    let trusted =
        [Ef([x, y, z]), Ef::from_base(w), Ef::from_base(key.fixed.1)].map(|v| c.constant(v));
    let wiring = c.gather(&trusted);
    // The prefix is transport framing only. The circuit reads a fixed
    // number of authenticated values from each expanded opening.
    let _: [u8; 4] = proof.word();
    for (tag, roots, index) in [(5, [second, first], 2), (6, [main, wiring], 0)] {
        fixed(c, &[Ef::from_u64(tag)]);
        let claims = [index + 1, index].map(|i| horner(c, &open[i], eta));
        whir(c, &policy, proof, roots, claims, |c, coins| {
            functional(c, &at, &squares, coins)
        });
    }
    Ok((outer, circuit))
}
