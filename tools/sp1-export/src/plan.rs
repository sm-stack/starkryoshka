//! Lower a validated SP1 verifier into a deterministic scalar program.
use super::{EF, F, GC, InnerConfig, SP1PcsProofInner, SP1RecursionProof};
use slop_algebra::{AbstractExtensionField, AbstractField, PrimeField32};
use sp1_recursion_circuit::witness::{WitnessWriter, Witnessable};
use sp1_recursion_executor::{
    Address, BaseAluOpcode, ExtAluOpcode, Instruction, MemAccessKind, RecursionProgram,
};
use std::{
    collections::{BTreeMap, VecDeque},
    fs,
};

#[derive(Default)]
struct Stream(VecDeque<Vec<u32>>);
impl WitnessWriter<InnerConfig> for Stream {
    fn write_bit(&mut self, bit: bool) {
        self.0.push_back(vec![u32::from(bit)]);
    }
    fn write_var(&mut self, value: F) {
        self.write_felt(value);
    }
    fn write_felt(&mut self, value: F) {
        self.0.push_back(vec![value.as_canonical_u32()]);
    }
    fn write_ext(&mut self, value: EF) {
        self.0.push_back(
            <EF as AbstractExtensionField<F>>::as_base_slice(&value)
                .iter()
                .map(PrimeField32::as_canonical_u32)
                .collect(),
        );
    }
}

type Reg = [u32; 4];
#[derive(Default)]
struct Tape {
    code: Vec<u8>,
    next: u32,
    constants: BTreeMap<u32, u32>,
}
impl Tape {
    fn gate<const N: usize>(&mut self, op: u8, ins: &[u32]) -> [u32; N] {
        self.code.push(op);
        for &i in ins {
            self.code.extend(i.to_le_bytes());
        }
        std::array::from_fn(|_| {
            self.next += 1;
            self.next - 1
        })
    }
    fn constant(&mut self, c: u32) -> u32 {
        if let Some(&w) = self.constants.get(&c) {
            return w;
        }
        let [w] = self.gate(1, &[c]);
        self.constants.insert(c, w);
        w
    }
    // The upstream compiler encodes assertions x == 0 as x / 0.
    // For variable denominators the circuit requires a genuine inverse.
    fn scalar(&mut self, op: u8, x: u32, y: u32) -> u32 {
        if op == 5 && y == 0 {
            self.gate::<0>(11, &[x]);
            return 1;
        }
        if op == 5 {
            return self.gate::<2>(op, &[x, y])[1];
        }
        self.gate::<1>(op, &[x, y])[0]
    }
    fn ext(&mut self, op: u8, x: Reg, y: Reg) -> Reg {
        if op == 7 && y == [0; 4] {
            self.gate::<0>(11, &x[..1]);
            self.gate::<0>(11, &x[1..2]);
            self.gate::<0>(11, &x[2..3]);
            self.gate::<0>(11, &x[3..]);
            return base(1);
        }
        if op == 7 {
            let result = self.gate::<8>(op, [x, y].as_flattened());
            return std::array::from_fn(|i| result[4 + i]);
        }
        self.gate(op, [x, y].as_flattened())
    }
}
impl Tape {
    fn prefix(
        &mut self,
        a: &sp1_recursion_executor::PrefixSumChecksIo<Address<F>>,
        regs: &mut [Reg],
    ) {
        // PrefixSumChecksChip (d83ed91f), lines 136–149, 246–273.
        // Wire IDs 0 and 1 are interned constants, not witness values.
        let mut acc = regs[at(a.one)];
        let mut field = regs[at(a.zero)][0];
        assert_eq!(acc, base(1), "prefix extension seed");
        assert_eq!(regs[at(a.zero)], base(0), "prefix field seed");
        assert_eq!(a.x1.len(), a.x2.len());
        assert_eq!(a.x1.len(), a.accs.len());
        assert_eq!(a.x1.len(), a.field_accs.len());
        for j in 0..a.x1.len() {
            let x = regs[at(a.x1[j])][0];
            let y = regs[at(a.x2[j])];
            let twice = self.scalar(2, x, x);
            let factor = self.scalar(3, twice, 1);
            let offset = self.scalar(3, 1, x);
            // Every emitted step is real. Constrain x1 even when the
            // caller did not obtain it from a bit decomposition.
            let boolean = self.scalar(4, x, offset);
            self.gate::<0>(11, &[boolean]);
            let mut lagrange = y.map(|w| self.scalar(4, factor, w));
            lagrange[0] = self.scalar(2, lagrange[0], offset);
            acc = self.ext(6, acc, lagrange);
            let two = self.scalar(2, field, field);
            field = self.scalar(2, x, two);
            regs[at(a.accs[j])] = acc;
            regs[at(a.field_accs[j])] = base(field);
        }
    }
    fn operation(&mut self, ins: &Instruction<F>, regs: &mut [Reg]) -> super::Result<()> {
        match ins {
            Instruction::BaseAlu(i) => {
                let op = match i.opcode {
                    BaseAluOpcode::AddF => 2,
                    BaseAluOpcode::SubF => 3,
                    BaseAluOpcode::MulF => 4,
                    BaseAluOpcode::DivF => 5,
                };
                let addr = i.addrs;
                regs[at(addr.out)] =
                    base(self.scalar(op, regs[at(addr.in1)][0], regs[at(addr.in2)][0]));
            }
            Instruction::ExtAlu(i) => {
                let addr = i.addrs;
                let [x, y] = [addr.in1, addr.in2].map(|v| regs[at(v)]);
                regs[at(addr.out)] = match i.opcode {
                    ExtAluOpcode::AddE => std::array::from_fn(|j| self.scalar(2, x[j], y[j])),
                    ExtAluOpcode::SubE => std::array::from_fn(|j| self.scalar(3, x[j], y[j])),
                    ExtAluOpcode::MulE => self.ext(6, x, y),
                    ExtAluOpcode::DivE => self.ext(7, x, y),
                };
            }
            Instruction::Select(i) => {
                let addr = i.addrs;
                let [lo, hi] =
                    self.gate(8, &[addr.bit, addr.in1, addr.in2].map(|v| regs[at(v)][0]));
                regs[at(addr.out1)] = base(lo);
                regs[at(addr.out2)] = base(hi);
            }
            Instruction::HintExt2Felts(i) => {
                let x = regs[at(i.input_addr)];
                for ((a, _), w) in i.output_addrs_mults.into_iter().zip(x) {
                    regs[at(a)] = base(w);
                }
            }
            Instruction::HintBits(i) => {
                let n = u32::try_from(i.output_addrs_mults.len())?;
                self.gate::<0>(9, &[regs[at(i.input_addr)][0], n]);
                for &(a, _) in &i.output_addrs_mults {
                    regs[at(a)] = base(self.next);
                    self.next += 1;
                }
            }
            Instruction::Poseidon2(i) => {
                let result: [u32; 16] = self.gate(10, &i.addrs.input.map(|a| regs[at(a)][0]));
                for (a, w) in i.addrs.output.into_iter().zip(result) {
                    regs[at(a)] = base(w);
                }
            }

            Instruction::PrefixSumChecks(i) => self.prefix(&i.addrs, regs),
            _ => return Err("unsupported SP1 opcode".into()),
        }
        Ok(())
    }
}

fn base(v: u32) -> Reg {
    [v, 0, 0, 0]
}
fn at(a: Address<F>) -> usize {
    a.as_usize()
}

pub(super) fn export(
    input: &SP1RecursionProof<GC, SP1PcsProofInner>,
    program: &RecursionProgram<F>,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut stream = Stream::default();
    Witnessable::<InnerConfig>::write(&input.vk, &mut stream);
    let key_words = stream.0.len();
    Witnessable::<InnerConfig>::write(&input.proof, &mut stream);
    let mut wire = Vec::<u8>::new();
    let mut regs = vec![[u32::MAX; 4]; program.total_memory];
    let mut tape = Tape::default();
    assert_eq!(tape.constant(0), 0);
    assert_eq!(tape.constant(1), 1);
    let mut hints = 0;
    // Key hints are public constants, never witness-controlled wires.
    for ins in program.inner.iter() {
        match ins.inner() {
            Instruction::Mem(i) if matches!(i.kind, MemAccessKind::Write) => {
                regs[at(i.addrs.inner)] =
                    i.vals.inner.0.map(|x| tape.constant(x.as_canonical_u32()));
            }
            Instruction::Hint(i) => {
                for &(a, _) in &i.output_addrs_mults {
                    let vs = stream.0.pop_front().ok_or("short witness")?;
                    let mut block = [0; 4];
                    for (w, x) in block.iter_mut().zip(vs) {
                        *w = if hints < key_words {
                            tape.constant(x)
                        } else {
                            wire.extend(x.to_le_bytes());
                            tape.gate::<1>(0, &[])[0]
                        };
                    }
                    hints += 1;
                    regs[at(a)] = block;
                }
            }
            Instruction::CommitPublicValues(i) => {
                let pv = i.pv_addrs;
                tape.gate::<0>(12, &pv.sp1_vk_digest.map(|a| regs[at(a)][0]));
                for word in pv.committed_value_digest {
                    tape.gate::<0>(13, &word.map(|a| regs[at(a)][0]));
                }
            }
            other => tape.operation(other, &mut regs)?,
        }
    }
    assert!(stream.0.is_empty());
    let compressed = miniz_oxide::deflate::compress_to_vec_zlib(&tape.code, 9);
    println!(
        "{} cells, code {} -> {} bytes, witness {} bytes",
        tape.next,
        tape.code.len(),
        compressed.len(),
        wire.len()
    );
    fs::write("verifier.z", compressed)?;
    fs::write("shrink.words", wire)?;
    constants()?;
    Ok(())
}

fn constants() -> std::io::Result<()> {
    use slop_koala_bear::{
        KoalaBear_BEGIN_EXT_CONSTS, KoalaBear_END_EXT_CONSTS, KoalaBear_PARTIAL_CONSTS,
    };
    use sp1_hypercube::operations::poseidon2::air::{
        external_linear_layer_mut, internal_linear_layer_mut,
    };
    let mut values = Vec::new();
    for round in KoalaBear_BEGIN_EXT_CONSTS
        .iter()
        .chain(KoalaBear_END_EXT_CONSTS.iter())
    {
        values.extend_from_slice(round);
    }
    values.extend_from_slice(&KoalaBear_PARTIAL_CONSTS[..]);
    // Column by column, expand ten partial rounds as a linear map
    // of the input and the ten committed nonlinear outputs.
    for initial in [false, true] {
        for j in 0..26 {
            let mut state = std::array::from_fn(|k| F::from_bool(k == j));
            if initial {
                external_linear_layer_mut(&mut state);
            }
            for k in 0..10 {
                values.push(state[0]);
                state[0] = F::from_bool(j == 16 + k);
                internal_linear_layer_mut(&mut state);
            }
            values.extend(state);
        }
    }
    fs::write(
        "constants.bin",
        values
            .into_iter()
            .flat_map(|v| v.as_canonical_u32().to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

#[cfg(test)]
mod tests {
    use super::{F, InnerConfig, Stream, Tape, Witnessable, base};
    use crate::Proof;
    use slop_algebra::AbstractField;
    use sp1_recursion_executor::{Address, PrefixSumChecksIo, RecursionPublicValues};
    use std::borrow::Borrow;

    fn words(field: &impl Witnessable<InnerConfig>) -> Vec<u32> {
        let mut stream = Stream::default();
        field.write(&mut stream);
        stream.0.into_iter().flatten().collect()
    }

    // Locate the exact typed sections used by the verifier's negative tests.
    #[test]
    fn witness_offsets() -> crate::Result<()> {
        let bytes = include_bytes!("../../../adapters/sp1-verifier/fixtures/shrink.bin");
        let proof: Proof = bincode::deserialize(bytes)?;
        let shard = &proof.proof;
        let witness = words(shard);
        assert!(
            witness
                .iter()
                .flat_map(|v| v.to_le_bytes())
                .eq(
                    include_bytes!("../../../adapters/sp1-verifier/fixtures/shrink.words")
                        .iter()
                        .copied()
                )
        );
        let locate = |part: Vec<u32>| {
            witness
                .windows(part.len())
                .position(|w| w == part)
                .ok_or("section missing")
        };
        let fri = &shard.evaluation_proof.pcs_proof.basefold_proof;
        let serialized_fri = words(fri);
        let count = serialized_fri.len();
        let end = locate(serialized_fri)? + count;
        assert_eq!(witness[end - 2..end - 1], words(&fri.pow_witness));
        assert_eq!(witness[end - 1..end], words(&fri.batch_grinding_witness));
        let positions = [
            locate(words(&shard.main_commitment))?,
            locate(words(&shard.opened_values))?,
            locate(words(&fri.query_phase_openings_and_proofs))?,
            end - 2,
            end - 1,
        ];
        assert_eq!(positions, [187, 9_076, 60_364, 229_712, 229_713]);
        let public: &RecursionPublicValues<F> = shard.public_values.as_slice().borrow();
        assert_eq!(locate(words(&public.committed_value_digest))?, 32);
        Ok(())
    }

    fn prefix_step(zero: u32, one: u32) -> Tape {
        let addr = |i| Address(F::from_canonical_u32(i));
        let operands = PrefixSumChecksIo {
            zero: addr(zero),
            one: addr(one),
            x1: vec![addr(2)],
            x2: vec![addr(3)],
            accs: vec![addr(4)],
            field_accs: vec![addr(5)],
        };
        let mut regs = [base(0), base(1), base(2), base(3), base(0), base(0)];
        let mut tape = Tape::default();
        for value in 0..4 {
            tape.constant(value);
        }
        tape.prefix(&operands, &mut regs);
        tape
    }

    #[test]
    #[should_panic(expected = "prefix field seed")]
    fn prefix_rejects_wrong_zero() {
        prefix_step(2, 1);
    }

    #[test]
    #[should_panic(expected = "prefix extension seed")]
    fn prefix_rejects_wrong_one() {
        prefix_step(0, 3);
    }

    #[test]
    fn prefix_emits_boolean_assertion() {
        let tape = prefix_step(0, 1);
        // Check the exact data flow to the zero assertion, independently
        // of the prefix recurrence that follows it.
        let mut expected = Tape::default();
        for value in 0..4 {
            expected.constant(value);
        }
        let twice = expected.scalar(2, 2, 2);
        expected.scalar(3, twice, 1);
        let complement = expected.scalar(3, 1, 2);
        let product = expected.scalar(4, 2, complement);
        expected.gate::<0>(11, &[product]);
        assert!(tape.code.starts_with(&expected.code));
    }
}
