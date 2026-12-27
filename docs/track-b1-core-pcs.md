# B1 · Poseidon2 BEEP for the universal core

Prototype based on 8446d5a. The shrink policy, program-chain rule, n20
layout and n19 machine stay fixed. Only the proof of that machine and the
proof it passes to L1 change. Both transcript contexts are specific to B1.

## Selection

The existing four-way WHIR verifier uses 3,471 rows. Even dropping the
first two levels of every path for free saves only 300 rows. An eight-way
node cannot hold eight four-lane digests in a width-16 permutation. The G0
19/15 WHIR option at 26 work bits still costs 2,853 rows. A fixed verifier
would need to receive the n20 machine's two commitments and replay its
relation. B1 instead reuses both random RS codes, with the first
interleaving widened to 128 base rows. The second has 32 cubic rows.
The evaluation points are the existing 63-bit Keccak samples in Goldilocks.
The four DEEP points and sumcheck challenges per code use the cubic field.

| Work in the 64-column circuit | Blocks of three rows |
|---|---:|
| Statement and commitment seed | 6 |
| Lookup transcript | 90 |
| Zerocheck and main openings | 26 + 21 |
| Final 128 cubic coefficients | 32 |
| 14 paths of 11 leaf blocks and 11 nodes | 308 |
| 10 paths of 8 leaf blocks and 11 nodes | 190 |
| Nine lookup layer checks | 9 |
| Total | 682 |

The second domain uses 21 random bits. Its unused high half is padded to
make an eleven-level quaternary tree. Keccak drives the public PCS draws,
so the verifier knows each index and evaluation point. The two weighted
leaf sums are linear claims directly on the input cells of the leaf
sponges. No query rows are needed. The first leaf's last four padding
lanes are pinned to zero. Duplicate indices keep their original weights.

After the second five folds, bind the final coefficients by continuing
the machine transcript. Sample the last queries, batch their answers and
the DEEP evaluations into the current claim with a fresh coin, and reduce
the resulting inner product in seven quadratic rounds. Stage B pins the
last multilinear evaluation against the private coefficients. The second
batch costs 14/|F| and the seven folds cost another 14/|F|. This trades
336 public bytes and a scalar for opening a full polynomial on L1.

Run `PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.core_pcs` for the
exact rational accounting. The model treats commitments as binding,
transcripts as ideal, and the shared domains as random as in the frozen
BEEP game. The union charges the domain errors twice. The remaining
terms use the existing arbitrary-interleaving certificates and check the
seven-fold constant. The wrapper figure excludes guest execution and is
not a concrete QROM reduction or a formal proof of the new implementation.
