import Refine.Chain
import Refine.Sumcheck

/-!
# A concrete sumcheck round is a BEEP round (Phase B7b)

`sumcheck_refines` composes `sumcheck_spec` with `Refine.Chain`: for any
domain `D` and claim weights `W`, the round polynomials the verifier
reconstructs (`c0`, `c2` read, `c1` derived) pass `Beep.runOk` from the
initial claim, `Beep.runV` is the final claim, and `Beep.runY` with the row
coins of slot `beta` is the final answers. The coins `ρ` are the elements of
the coin slots the round wrote.
-/

noncomputable section

namespace Refine

open Beep Tarn

/-- **Sumcheck refinement, BEEP form.** -/
theorem sumcheck_refines {s s' : Array ℕ} {first : ℕ} {cd : Call} (hf : first = 0 ∨ first = 5)
    (hpos : s[101]! < 2 ^ 64) (hcl : Lim 0x4000000000000000000 s[100]!)
    (hy : ∀ t : Fin 4, Lim 0x4000000000000000000 s[139 + (t : ℕ)]!)
    (hb : ∀ j < 20, StageB.Bounds.Wide s[119 + j]!)
    (e : StageB.sumcheck s first (first + 5) cd = .ok s') {n K : ℕ} (D : Fin n → F)
    (W : Rows 5 → Fin K → F) :
    let ρ : ℕ → F := fun j => toF s'[105 + first + j]!
    let ms := sumMsgs (c0At cd s[101]!) (c2At cd s[101]!) ρ (toF s[100]!) 5
    let cn : ℕ → Fin 4 → F := fun j t => toF s[119 + 5 * (t : ℕ) + (4 - j)]!
    runOk D 5 W (toF s[100]!) ms (fun i => ρ i) ∧
      runV 5 W (toF s[100]!) ms (fun i => ρ i) = toF s'[100]! ∧
      runY cn 5 (fun t => toF s[139 + (t : ℕ)]!) (fun i => eAt cd s[101]! i) (fun i => ρ i) =
        (fun t : Fin 4 => toF s'[139 + (t : ℕ)]!) ∧
      (∀ j < 5, Lim 0xffffffff00000001 s'[105 + first + j]!) := by
  obtain ⟨-, -, hco, -, hcv, hyv, -⟩ := sumcheck_spec hf hpos hcl hy hb e
  obtain ⟨ok, hv⟩ := runOk_sumMsgs D 5 W (c0At cd s[101]!) (c2At cd s[101]!)
    (fun j => toF s'[105 + first + j]!) (toF s[100]!)
  refine ⟨ok, by rw [hv, hcv], ?_, hco⟩
  refine (runY_ySeq (fun j t => toF s[119 + 5 * (t : ℕ) + (4 - j)]!) 5
    (fun j t => toF s[119 + 5 * (t : ℕ) + j]!) (eAt cd s[101]!) (fun j => toF s'[105 + first + j]!)
    (fun t => toF s[139 + (t : ℕ)]!) (fun i hi => by funext t; congr 3; omega)).trans ?_
  funext t; rw [(hyv t).2]

end Refine

end
