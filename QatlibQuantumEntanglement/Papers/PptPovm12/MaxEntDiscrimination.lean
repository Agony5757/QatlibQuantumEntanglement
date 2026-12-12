module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import QatlibQuantumEntanglement.Papers.PptIndist17.DefinitePairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# PPT discrimination of the maximally entangled state and its complement

Yu, Duan and Ying, arXiv:1209.4222v2, §IV and Theorem 9.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptPovm12

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.PptIndist17
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The state proportional to the orthogonal complement in Theorem 9. -/
noncomputable def complementDensity : Matrix (I × I) (I × I) ℂ :=
  ((((Fintype.card I : ℝ) ^ 2 - 1)⁻¹ : ℝ) : ℂ) • (1 - maximallyEntangledProjector)

private theorem complement_posSemidef [Nonempty I] :
    (1 - maximallyEntangledProjector (I := I)).PosSemidef := by
  let P := maximallyEntangledProjector (I := I)
  have hc : 0 ≤ ((Fintype.card I : ℂ)⁻¹) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    positivity
  have hP : P.IsHermitian :=
    ((Matrix.posSemidef_vecMulVec_self_star (fun p : I × I => if p.1 = p.2 then 1 else 0)).smul
      hc).isHermitian
  have hP2 : P * P = P := maximallyEntangledProjector_mul_self
  have hgram : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP2]; abel
  change (1 - P).PosSemidef
  rw [← hgram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The normalized complement has trace one and a strictly positive
partial transpose whenever the local dimension is at least two. -/
theorem complementDensity_pptDefinite (hd : 2 ≤ Fintype.card I) :
    PptDefinite (complementDensity (I := I)) ∧ (complementDensity (I := I)).trace = 1 := by
  let d : ℝ := Fintype.card I
  let c := (d ^ 2 - 1)⁻¹
  let P := maximallyEntangledProjector (I := I)
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd₀ : 0 < d := by linarith
  have hcd : 0 < d ^ 2 - 1 := by nlinarith
  have hc : 0 < c := inv_pos.mpr hcd
  have hd₁ : 0 < 1 - d⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hPT : partialTransposeRef (complementDensity (I := I)) =
      (c : ℂ) • ((↑(1 - d⁻¹) : ℂ) • 1 + (↑d⁻¹ : ℂ) • (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip)) := by
    have hline : partialTransposeRef (complementDensity (I := I)) =
        (c : ℂ) • (1 - partialTransposeRef P) := by
      ext p q
      rcases p with ⟨a,b⟩
      rcases q with ⟨x,y⟩
      simp [complementDensity, c, d, P, partialTransposeRef_apply, Matrix.one_apply, Prod.mk.injEq,
        eq_comm (a := a) (b := x)]
    rw [hline, show partialTransposeRef P = (↑d⁻¹ : ℂ) • QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip by
      simpa [d, P, Complex.ofReal_inv] using partialTranspose_maximallyEntangledProjector (I := I)]
    congr 1
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, smul_sub, one_smul]
    abel
  refine ⟨⟨complement_posSemidef.smul (Complex.zero_le_real.mpr hc.le), ?_⟩, ?_⟩
  · rw [hPT]
    change (c • ((1 - d⁻¹) • (1 : Matrix (I × I) (I × I) ℂ) +
      d⁻¹ • (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip))).PosDef
    have hA : ((1 - d⁻¹) • (1 : Matrix (I × I) (I × I) ℂ)).PosDef :=
      Matrix.PosDef.one.smul hd₁
    have hB : (d⁻¹ • (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip
        (I := I))).PosSemidef := one_sub_flip_posSemidef.smul (inv_nonneg.mpr hd₀.le)
    exact (hA.add_posSemidef hB).smul hc
  · have hsize : (Fintype.card (I × I) : ℂ) = ((d ^ 2 : ℝ) : ℂ) := by
      rw [Fintype.card_prod, pow_two]
      simp [d]
    change ((c : ℂ) • (1 - P)).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hsize,
      show P.trace = 1 from maximallyEntangledProjector_trace, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, smul_eq_mul, ← Complex.ofReal_mul]
    norm_cast
    exact inv_mul_cancel₀ hcd.ne'


/-- Theorem 9. A nonzero PPT effect cannot click exclusively on the
maximally entangled state for any finite number of copies. -/
theorem no_unambiguous_ppt_effect (hd : 2 ≤ Fintype.card I) (n : ℕ)
    (E : Matrix ((Fin n → I) × (Fin n → I)) ((Fin n → I) × (Fin n → I)) ℂ)
    (hE : (partialTransposeRef E).PosSemidef)
    (hzero : (tensorPower complementDensity n * E).trace = 0) :
    (tensorPower maximallyEntangledProjector n * E).trace = 0 := by
  rw [effect_eq_zero_of_zero_pairing_tensorPower (complementDensity_pptDefinite hd).1 n hE hzero,
    Matrix.mul_zero, Matrix.trace_zero]

end QatlibQuantumEntanglement.Papers.PptPovm12
