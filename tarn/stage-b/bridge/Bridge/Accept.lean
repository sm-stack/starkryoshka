import Bridge.Bytecode
import Bridge.Run
import Refine.Accept

/-!
# The shipped bytecode, end to end in the BEEP game

`bytecode_refines_beep`: a call on which the deployed core `Verified.code`
returns `res`, with its three satellites at their pinned addresses and for
an arbitrary `Chain.hash`, returns `[1]`, is an accepting `verify`, and the
statement, prover, round-zero word and coins read off its transcript
(`Refine.Decode`) are accepted by the game's verifier `Beep.accept` for the
concrete model `concreteModel (stmt cd A)` with the transcript's query
domains `x0 cd`, `x1 cd`. `run_det`: those decoded objects are the same for
every run, i.e. determined by the call.

The soundness side is `Refine.Acc.run_sound` in `../soundness`: every
`Decode.Run` lies in the accepting event of its decoded statement, prover and
word, and when the statement has no valid trace that event has density at most
`epsTotal` over uniform domains and coins
(`beep_stage_b_sound_concrete`, `beep_composed_{nonzk,zk}_concrete`). It is
not re-proved here: its Dual-LP certificate modules (`Beep.Certs.Round0/1`)
need more memory to compile than the bridge's budget, so the bridge imports
only the concrete model (`Refine.Model`, `Beep.Shape`), not the bound. Both
packages compile the same `Refine`, `Beep` and `../src` files at the same Tarn
revision. The bound is over uniformly random domains and coins; on chain they
are hash outputs of the transcript (Fiat–Shamir). That step, the
random-oracle model, is the one link of the chain not proved in Lean.
-/

namespace Bridge

open Tarn Beep BeepSoundness Refine Refine.Model Refine.Decode Refine.Acc

/-- **The decoded objects are determined by the call**: any two runs of the
same call decode to the same statement, prover, round-zero word and coins
(they read only stage outputs, which `verify` computes). -/
theorem run_det {cd : Call} {A B : Arr} (HA : Run cd A) (HB : Run cd B) :
    stmt cd A = stmt cd B ∧ prover cd A = prover cd B ∧ U0 cd A = U0 cd B ∧ coins cd A = coins cd B := by
  have e1 : A.c1 = B.c1 := by have h := HA.h1.symm.trans HB.h1; injection h
  have e2 : A.c2 = B.c2 := by have h := HA.h2; rw [e1] at h; have h := h.symm.trans HB.h2; injection h
  have e3 : A.c3 = B.c3 := by have h := HA.h3; rw [e2] at h; have h := h.symm.trans HB.h3; injection h
  have e4 : A.c4 = B.c4 := by have h := HA.h4; rw [e3] at h; have h := h.symm.trans HB.h4; injection h
  have e5 : A.c5 = B.c5 := by have h := HA.h5; rw [e4] at h; have h := h.symm.trans HB.h5; injection h
  have f1 : A.s1 = B.s1 := by have h := HA.h6; rw [e5] at h; have h := h.symm.trans HB.h6; injection h
  have f2 : A.s2 = B.s2 := by have h := HA.h7; rw [f1] at h; have h := h.symm.trans HB.h7; injection h
  have f3 : A.s3 = B.s3 := by have h := HA.h8; rw [f2] at h; have h := h.symm.trans HB.h8; injection h
  have f4 : A.s4 = B.s4 := by have h := HA.h9; rw [f3] at h; have h := h.symm.trans HB.h9; injection h
  have f5 : A.s5 = B.s5 := by have h := HA.h10; rw [f4] at h; have h := h.symm.trans HB.h10; injection h
  have f6 : A.s6 = B.s6 := by have h := HA.h11; rw [f5] at h; have h := h.symm.trans HB.h11; injection h
  have f7 : A.s7 = B.s7 := by have h := HA.h12; rw [f6] at h; have h := h.symm.trans HB.h12; injection h
  have f8 : A.s8 = B.s8 := by have h := HA.h13; rw [f7] at h; have h := h.symm.trans HB.h13; injection h
  have f9 : A.s9 = B.s9 := by have h := HA.h14; rw [f8] at h; have h := h.symm.trans HB.h14; injection h
  have f10 : A.s10 = B.s10 := by have h := HA.h15; rw [f9] at h; have h := h.symm.trans HB.h15; injection h
  have f11 : A.s11 = B.s11 := by have h := HA.h16; rw [f10] at h; have h := h.symm.trans HB.h16; injection h
  have f12 : A.s12 = B.s12 := by have h := HA.h17; rw [f11] at h; have h := h.symm.trans HB.h17; injection h
  have f13 : A.s13 = B.s13 := by have h := HA.h18; rw [f12] at h; have h := h.symm.trans HB.h18; injection h
  have f14 : A.s14 = B.s14 := by have h := HA.h19; rw [f13] at h; have h := h.symm.trans HB.h19; injection h
  have g1 : A.t1 = B.t1 := by have h := HA.h20; rw [f9] at h; have h := h.symm.trans HB.h20; injection h
  clear HA HB
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stmt zvW chainOf cf3 cf1
    simp only [e1, e2, e3, e4, e5]
  · unfold prover U1w
    simp only [f1, f2, f8, f9, f11, f12, g1]
  · unfold U0
    simp only [f5]
  · unfold coins h0
    simp only [e2, e3, e5, f1, f2, f3, f4, f8, f9, f10]

/-- **The shipped bytecode, end to end in the game.** A call on which the
deployed core `Verified.code` returns `res`, with the three satellites at
their pinned addresses and for an arbitrary `Chain.hash`, returns `[1]`, is
an accepting `verify`, and the statement, prover, round-zero word and coins
decoded from its transcript are accepted by `Beep.accept` for the concrete
model with the transcript's query domains. -/
theorem bytecode_refines_beep (cd : Call)
    (pin0 : cd.chain.codeAt 0xc066689da58202b4bf35169cab3fe4b2aee0de04 = ArtifactSat0.code)
    (pin1 : cd.chain.codeAt 0xad5d4bc02b2b8412c0be1f2d17ca068859520de9 = ArtifactSat1.code)
    (pin2 : cd.chain.codeAt 0x6f855398ae3671e422308177892bb14cf77445f3 = ArtifactSat2.code)
    {res : List Nat} (h : Returns cd Verified.code res) :
    res = [1] ∧ verify cd = .ok [1] ∧ ∃ A : Arr, Run cd A ∧
      accept (withDomains (concreteModel (stmt cd A)) embed63 (x0 cd) (x1 cd)) (prover cd A) (U0 cd A)
        (coins cd A) := by
  obtain ⟨e, rfl⟩ := bytecode_verify cd pin0 pin1 pin2 h
  obtain ⟨-, A, H⟩ := verify_run e
  exact ⟨rfl, e, A, H, accept_of_run H⟩

end Bridge
