//! Trace the production AIR once per selector mask. Fold constants and
//! remove dead gates, then assign temporary slots in last-use order.
//! The device receives only straight-line field operations, never pointers.
use super::*;
use std::{
    cell::RefCell,
    ops::{Add, AddAssign, Mul, Sub, SubAssign},
};

#[derive(Clone, Copy)]
enum Arg {
    Constant(Ef),
    Parameter(usize),
    Gate(usize),
}
#[derive(Clone, Copy)]
struct Gate {
    op: u16,
    args: [Arg; 3],
}
#[derive(Default)]
pub(super) struct Graph(RefCell<Vec<Gate>>);

#[derive(Clone, Copy)]
pub(super) enum Value<'a> {
    Constant(Ef),
    Parameter(&'a Graph, usize),
    Wire(&'a Graph, usize),
}
use Value::{Constant, Parameter, Wire};
const ZERO: Value<'static> = Constant(Ef::ZERO);

impl PartialEq for Value<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Constant(a), Constant(b)) => a == b,
            (Parameter(g, i), Parameter(h, j)) | (Wire(g, i), Wire(h, j)) => {
                std::ptr::eq(g, h) && i == j
            }
            _ => false,
        }
    }
}
impl From<Ef> for Value<'_> {
    fn from(x: Ef) -> Self {
        Constant(x)
    }
}
impl fixed::Scalar for Value<'_> {}

impl<'a> Value<'a> {
    fn op(op: u16, args: [Self; 3]) -> Self {
        let graph = args
            .iter()
            .find_map(|x| match x {
                Parameter(g, _) | Wire(g, _) => Some(*g),
                _ => None,
            })
            .unwrap();
        graph.push(op, args)
    }
    fn fma(self, b: Self, c: Self) -> Self {
        match (self, b) {
            (Constant(x), Constant(y)) => Constant(x * y) + c,
            (Constant(Ef::ZERO), _) | (_, Constant(Ef::ZERO)) => c,
            (Constant(Ef::ONE), v) | (v, Constant(Ef::ONE)) => v + c,
            (Constant(Ef([Fp::MINUS_ONE, Fp::ZERO, Fp::ZERO])), v)
            | (v, Constant(Ef([Fp::MINUS_ONE, Fp::ZERO, Fp::ZERO]))) => c - v,
            (k @ Constant(Ef([_, Fp::ZERO, Fp::ZERO])), v)
            | (v, k @ Constant(Ef([_, Fp::ZERO, Fp::ZERO]))) => Self::op(3, [v, k, c]),
            _ => Self::op(4, [self, b, c]),
        }
    }
}
impl Add for Value<'_> {
    type Output = Self;
    fn add(self, y: Self) -> Self {
        match (self, y) {
            (Constant(x), Constant(y)) => Constant(x + y),
            (Constant(Ef::ZERO), v) | (v, Constant(Ef::ZERO)) => v,
            _ => Self::op(1, [self, y, ZERO]),
        }
    }
}
impl Sub for Value<'_> {
    type Output = Self;
    fn sub(self, y: Self) -> Self {
        match (self, y) {
            (Constant(x), Constant(y)) => Constant(x - y),
            (_, Constant(Ef::ZERO)) => self,
            _ if self == y => ZERO,
            _ => Self::op(2, [self, y, ZERO]),
        }
    }
}
impl Mul for Value<'_> {
    type Output = Self;
    fn mul(self, y: Self) -> Self {
        self.fma(y, ZERO)
    }
}
impl Mul<Fp> for Value<'_> {
    type Output = Self;
    fn mul(self, y: Fp) -> Self {
        self * Constant(y.into())
    }
}
impl AddAssign for Value<'_> {
    fn add_assign(&mut self, y: Self) {
        *self = *self + y;
    }
}
impl SubAssign for Value<'_> {
    fn sub_assign(&mut self, y: Self) {
        *self = *self - y;
    }
}

impl<'a> Arith for &'a Graph {
    type V = Value<'a>;
    fn constant(&mut self, c: Ef) -> Self::V {
        Constant(c)
    }
    fn fma(&mut self, x: Self::V, y: Self::V, d: Self::V) -> Self::V {
        x.fma(y, d)
    }
    fn dot(&mut self, pairs: &[(Self::V, Self::V)], d: Self::V) -> Self::V {
        pairs.iter().fold(d, |v, &(x, y)| x.fma(y, v))
    }
    fn absent(&self, v: Self::V) -> bool {
        v == ZERO
    }
    fn seventh(&mut self, x: Self::V, k: Fp) -> Self::V {
        match x {
            Constant(v) => Constant(starkryoshka_rvm::gadgets::sbox(v + k)),
            _ => Value::op(5, [x, Constant(k.into()), ZERO]),
        }
    }
}

// Low half of each instruction: opcode, destination, a, b. High half:
// c. Opcodes 16 and up load column op - 16. Operand bit 15 selects
// a constant. 0x7fff and 0x7ffe forward the last two
// results, so a dot-product chain need not touch scratch.
const LAST: u16 = 0x7fff;
const PREVIOUS: u16 = LAST - 1;
const CONST: u16 = 0x8000;
pub(super) struct Program {
    pub code: Vec<[u64; 2]>,
    pub constants: Vec<Ef>,
    pub slots: usize,
    pub bindings: Vec<(usize, usize)>,
}
impl Graph {
    pub fn parameters<'a>(&'a self) -> impl FnMut(Ef) -> Value<'a> {
        let mut next = 0;
        move |_| {
            next += 1;
            Parameter(self, next - 1)
        }
    }

    pub(super) fn push<'a>(&'a self, op: u16, args: [Value<'a>; 3]) -> Value<'a> {
        let mut gates = self.0.borrow_mut();
        let id = gates.len();
        gates.push(Gate {
            op,
            args: args.map(|x| match x {
                Constant(c) => Arg::Constant(c),
                Parameter(_, i) => Arg::Parameter(i),
                Wire(_, i) => Arg::Gate(i),
            }),
        });
        Wire(self, id)
    }

    pub fn input(&self, col: usize) -> Value<'_> {
        self.push(16 + col as u16, [ZERO; 3])
    }

    pub fn compile(&self, result: Value<'_>, budget: usize) -> Result<Program> {
        // Emit operands immediately before use, accumulator first. Iterative
        // postorder also handles long Horner chains on small worker stacks.
        let Wire(_, root) = self.push(6, [result, ZERO, ZERO]) else {
            unreachable!()
        };
        let gates = self.0.borrow();
        let gates = [Order::Local, Order::Pressure, Order::Trace]
            .into_iter()
            .filter_map(|order| schedule(&gates, root, order, budget).ok())
            .min_by_key(Vec::len)
            .ok_or("no bounded AIR schedule")?;
        let root = gates.len() - 1;
        let mut last = vec![0; gates.len()];
        for (pc, g) in gates.iter().enumerate() {
            for arg in g.args {
                if let Arg::Gate(j) = arg {
                    last[j] = pc;
                }
            }
        }
        let mut code = Vec::with_capacity(gates.len());
        let mut constants = vec![Ef::ZERO];
        let mut bindings = Vec::new();
        let mut slots = 0;
        let mut free = Vec::new();
        let mut assigned = vec![LAST; gates.len()];
        // Round zero has base inputs, but transcript parameters remain
        // cubic even when a particular binding happens to be a base value.
        // Infer on the scheduled SSA, before physical slot reuse.
        let mut base = vec![false; gates.len()];
        for (pc, gate) in gates.iter().enumerate() {
            let mut mask = 0u64;
            for (k, arg) in gate.args.iter().enumerate() {
                let scalar = match *arg {
                    Arg::Constant(v) => v.0[1] == Fp::ZERO && v.0[2] == Fp::ZERO,
                    Arg::Parameter(_) => false,
                    Arg::Gate(j) => base[j],
                };
                mask |= u64::from(scalar) << k;
            }
            base[pc] = mask == 7;
            let mut args = [0u16; 3];
            for (dst, arg) in args.iter_mut().zip(gate.args) {
                *dst = match arg {
                    Arg::Constant(Ef::ZERO) => CONST,
                    arg @ (Arg::Constant(_) | Arg::Parameter(_)) => {
                        if constants.len() >= usize::from(CONST) {
                            return Err("AIR constant limit".into());
                        }
                        constants.push(match arg {
                            Arg::Parameter(index) => {
                                bindings.push((constants.len(), index));
                                Ef::ZERO
                            }
                            Arg::Constant(c) => c,
                            _ => unreachable!(),
                        });
                        CONST | (constants.len() - 1) as u16
                    }
                    Arg::Gate(j) => {
                        if last[j] == pc && assigned[j] != LAST {
                            free.push(assigned[j]);
                            last[j] = 0;
                        }
                        if pc - 1 == j {
                            LAST
                        } else if pc >= 2 && pc - 2 == j {
                            PREVIOUS
                        } else {
                            assigned[j]
                        }
                    }
                };
            }
            let dst = if pc == root || last[pc] <= pc + 2 {
                LAST
            } else if let Some(slot) = free.pop() {
                slot
            } else {
                if slots >= usize::from(PREVIOUS) {
                    return Err("AIR temporary limit".into());
                }
                slots += 1;
                (slots - 1) as u16
            };
            assigned[pc] = dst;
            let [a, b, c] = args.map(u64::from);
            code.push([
                u64::from(gate.op) | u64::from(dst) << 16 | a << 32 | b << 48,
                c | mask << 16,
            ]);
        }
        Ok(Program {
            code,
            constants,
            slots,
            bindings,
        })
    }
}

enum Order {
    Local,
    Pressure,
    Trace,
}

// Sethi-Ullman ordering minimizes the number of suspended operands for
// each expression tree. Bound sharing across groups separately: cold
// subexpressions (especially column loads) can be cheaper to emit again
// than to keep in every lane of every block. Pins protect pending parents.
// Rewrite to SSA before last-use allocation, including register forwarding.
fn schedule(gates: &[Gate], root: usize, order: Order, budget: usize) -> Result<Vec<Gate>> {
    let mut pressure = vec![1usize; gates.len()];
    let mut children = Vec::with_capacity(gates.len());
    for (i, g) in gates.iter().enumerate() {
        let mut args = g.args.map(|a| match a {
            Arg::Gate(j) => Some(j),
            _ => None,
        });
        if matches!(order, Order::Pressure) {
            args.sort_by_key(|a| std::cmp::Reverse(a.map(|j| pressure[j])));
        } else {
            // Tracing order preserves locality between adjacent constraints,
            // especially successive Poseidon rounds. Defer column reads.
            args.sort_by_key(|a| a.map(|j| (gates[j].op >= 16, j)));
        }
        for (k, &j) in args.iter().flatten().enumerate() {
            pressure[i] = pressure[i].max(pressure[j] + k);
        }
        children.push(args);
    }
    // Precompute use positions on the unsplit DAG. Evict the most
    // distant use, breaking ties in favor of reloading columns.
    let mut stack = vec![(root, false)];
    let mut visited = vec![false; gates.len()];
    let mut sequence = Vec::new();
    while let Some((i, emit)) = stack.pop() {
        if emit {
            if gates[i].op < 16 || !matches!(order, Order::Trace) {
                sequence.push(i);
            }
        } else if !visited[i] {
            visited[i] = true;
            stack.push((i, true));
            for &j in children[i].iter().rev().flatten() {
                stack.push((j, false));
            }
        }
    }
    // A linear trace is especially effective for interleaved state updates.
    if matches!(order, Order::Trace) {
        sequence.sort_unstable();
    }
    let mut position = vec![0; gates.len()];
    let mut uses = vec![Vec::new(); gates.len()];
    for (pc, &i) in sequence.iter().enumerate() {
        position[i] = pc;
        for &j in children[i].iter().flatten() {
            uses[j].push(pc);
        }
    }
    let mut out = Vec::new();
    let mut live: Vec<usize> = Vec::new();
    let mut copy = vec![None; gates.len()];
    let mut pins = vec![0usize; gates.len()];

    let mut cursor = 0;
    let targets = if matches!(order, Order::Trace) {
        &sequence[..]
    } else {
        std::slice::from_ref(&root)
    };
    for &target in targets {
        stack.push((target, false));
        while let Some((i, emit)) = stack.pop() {
            if !emit && copy[i].is_none() {
                stack.push((i, true));
                for &j in children[i].iter().rev().flatten() {
                    stack.push((j, false));
                }
                continue;
            }
            if emit {
                let mut g = gates[i];
                for a in &mut g.args {
                    if let Arg::Gate(j) = a {
                        pins[*j] -= 1;
                        *j = copy[*j].ok_or("missing pinned operand")?;
                    }
                }

                cursor = cursor.max(position[i]);
                if live.len() == budget {
                    let victim = (0..live.len())
                        .filter(|&k| pins[live[k]] == 0)
                        .max_by_key(|&k| {
                            let j = live[k];
                            let next = uses[j].partition_point(|&p| p <= cursor);
                            (
                                uses[j].get(next).copied().unwrap_or(usize::MAX),
                                gates[j].op >= 16,
                            )
                        })
                        .ok_or("AIR expression exceeds slot budget")?;
                    copy[live.swap_remove(victim)] = None;
                }
                if out.len() >= sequence.len() * 4 {
                    return Err("AIR rematerialization limit".into());
                }
                copy[i] = Some(out.len());
                live.push(i);
                out.push(g);
            }
            pins[i] += 1;
        }
        pins[target] -= 1;
    }
    Ok(out)
}
