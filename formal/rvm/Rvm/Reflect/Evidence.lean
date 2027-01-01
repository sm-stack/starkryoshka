/-! The data of a certificate for one recursive verifier, and for a shrink program.

`core/rvm/src/aggregate/tests/lean_certificate.rs` writes it, and `Rvm.Reflect.Certificate` and
`Rvm.Reflect.Wrapper` check it. This module has only the types, so the exported data does not
depend on the checks. It imports nothing. -/
namespace Rvm.Reflect

/-- A reference of the compiler to one row or cell of the program. -/
inductive Evidence where
  /-- Gate `k`, counted over all lanes of the gate rows. -/
  | gate (k : Nat)
  /-- Sum `k` of the dot rows. -/
  | dot (k : Nat)
  /-- Lane `k` of the seventh power rows. -/
  | sbox (k : Nat)
  /-- Digit row `k`. -/
  | digit (k : Nat)
  /-- Constant `k` of the program, in cell `16 + k`. -/
  | constant (k : Nat)

/-- The rows that the steps of each part use, in the order of the steps. -/
structure Sections where
  /-- The description of the key in the first message. -/
  description : List Evidence
  /-- Padding and copies on the input tape. -/
  tape : List Evidence
  /-- The reserved cells of the folding coins. -/
  coins : List Evidence
  /-- The sumcheck for the constraint. -/
  zerocheck : List Evidence
  /-- The batched openings of both tables. -/
  openings : List Evidence
  /-- The claims of all rounds. -/
  claims : List Evidence
  /-- The last equation. -/
  terminal : List Evidence
  /-- The rows that only a verifier of a proof with a policy `AGG_*` has. -/
  regular : List Evidence
  /-- Proof of work and query indices. -/
  queries : List Evidence
  /-- The selectors at the point of the zerocheck. -/
  selectors : List Evidence
  /-- The constraint of the opened row. -/
  row : List Evidence

/-- The addresses and rows of one verifier. A message of several elements has its first cell
here, and the other ones follow it. -/
structure Certificate where
  /-- First cell of the first message. -/
  input : Nat
  /-- The challenge after this message. -/
  output : Nat
  /-- First reserved cell of the folding coins. -/
  coins : Nat
  /-- The messages with the roots of `main` and `aux` and the first claims on them. -/
  commits : Nat × Nat
  zerocheck : List Nat
  /-- The opened cells of `main` and `aux`. -/
  opened : Nat × Nat
  fold : List Nat
  /-- The message with the root of round `i + 1`. -/
  root : List Nat
  answer : List Nat
  closing : Nat
  nonce : List Nat
  /-- The challenges `beta`, `gamma` and `alpha`. -/
  bus : Nat × Nat × Nat
  rho : List Nat
  point : List Nat
  /-- The challenges that batch the openings, the two tables and the first claims. -/
  batch : Nat × Nat × Nat
  coin : List Nat
  ood : List Nat
  work : List Nat
  query : List (List Nat)
  value : List (List Nat)
  mix : List Nat
  /-- The folds of each round: base folds in round zero, then extension folds. -/
  folds : List (List Nat)
  /-- The first equality row of each claim. -/
  equality : List (List Nat)
  /-- The claim of the zerocheck. -/
  claim : Nat
  /-- The batched openings of `main` and `aux`. -/
  values : Nat × Nat
  /-- The squarings of the challenge that batches the openings. -/
  squares : List Nat
  /-- The claim after all folds. -/
  last : Nat
  /-- The weight of each claim, and the output of its equality rows. -/
  weights : List (List Nat)
  sums : List (List Nat)
  selectors : List Nat
  evidence : Sections

/-- The verifier of a shrink program, and the rows that wrap its statement into the outer one. -/
structure ShrinkCertificate where
  verifier : Certificate
  /-- The extension fold that compresses the inner program and key. -/
  compress : Nat
  /-- The squarings of the eight cells, the compression and the public words. -/
  wrapper : List Evidence

end Rvm.Reflect
