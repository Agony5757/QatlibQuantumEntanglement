module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks

/-!
# The antidiagonal PPT region of qubit–qudit X-states

Wang and Bernád, arXiv:2412.20979v2, §§2.2–2.3 and the qubit–qudit constraints.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.XStateVol24

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped ComplexOrder

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Simultaneous positivity and PPT restrict each squared complex coherence
to the minimum of its two allowed diagonal products. -/
theorem xState_ppt_iff (e : B ≃ B) (he : Function.Involutive e)
    (a d : B → ℝ) (z : B → ℂ) :
    ((xState e a d z).PosSemidef ∧ (partialTransposeRef (xState e a d z)).PosSemidef) ↔
      ∀ b, 0 ≤ a b ∧ 0 ≤ d b ∧
        Complex.normSq (z b) ≤ min (a b * d b) (a (e b) * d (e b)) := by
  rw [partialTranspose_xState e he, xState_posSemidef_iff, xState_posSemidef_iff]
  simp only [Complex.star_def, Complex.normSq_conj]
  constructor
  · rintro ⟨h, hpt⟩ b
    refine ⟨(h b).1, (h b).2.1, le_min (h b).2.2 ?_⟩
    simpa only [he b] using (hpt (e b)).2.2
  · intro h
    refine ⟨fun b => ⟨(h b).1, (h b).2.1, (le_min_iff.mp (h b).2.2).1⟩, ?_⟩
    intro b
    refine ⟨(h b).1, (h b).2.1, ?_⟩
    simpa only [he b] using (le_min_iff.mp (h (e b)).2.2).2

end QatlibQuantumEntanglement.Papers.XStateVol24
