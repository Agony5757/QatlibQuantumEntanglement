module

public import QatlibQuantumEntanglement.Concepts.Separability.Decomposable
public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Circulant witnesses and their PPT test states

Chruściński and Wudarski, arXiv:1105.4821v1, Proposition 1 and
Eqs. (11)–(12). The overall positive normalization is omitted.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QutritWitness11

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped ComplexOrder

/-- Product computational coordinates for a pair of qutrits. -/
abbrev QutritPair := Fin 3 × Fin 3

/-- The Choi matrix in Eq. (11), before multiplication by N/3. -/
def circulantWitness (a b c : ℝ) : Matrix QutritPair QutritPair ℂ :=
  fun p q =>
    if p = q then
      if p.1 = p.2 then (a : ℂ) else if p.2 = p.1 + 1 then (b : ℂ) else (c : ℂ)
    else if p.1 = p.2 ∧ q.1 = q.2 then -1 else 0

/-- The unnormalized tester in Eq. (12). -/
noncomputable def pptTester (ε : ℝ) : Matrix QutritPair QutritPair ℂ :=
  pureState (fun p => if p.1 = p.2 then 1 else 0) +
    diagonal (fun p => if p.2 = p.1 + 1 then (ε : ℂ)
      else if p.2 = p.1 + 2 then (ε : ℂ)⁻¹ else 0)

/-- The positive tester is a diagonal positive matrix plus one projector. -/
theorem pptTester_posSemidef {ε : ℝ} (hε : 0 < ε) : (pptTester ε).PosSemidef := by
  apply (Matrix.posSemidef_vecMulVec_self_star _).add
  apply Matrix.PosSemidef.diagonal
  intro p
  dsimp only
  split_ifs
  · exact Complex.zero_le_real.mpr hε.le
  · rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hε.le)
  · exact le_rfl

private noncomputable def swappedPairKet (s : ℂ) (i : Fin 3) (p : QutritPair) : ℂ :=
  if p = (i, i + 1) then s else if p = (i + 1, i) then s⁻¹ else 0

set_option maxHeartbeats 2000000 in
private theorem partialTranspose_pptTester_eq {ε : ℝ} (hε : 0 < ε) :
    partialTransposeRef (pptTester ε) =
      diagonal (fun p : QutritPair => if p.1 = p.2 then (1 : ℂ) else 0) +
        ∑ i : Fin 3, pureState (swappedPairKet ((Real.sqrt ε : ℝ) : ℂ) i) := by
  have hs : (((Real.sqrt ε : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hε).ne'
  have hsq : ((Real.sqrt ε : ℝ) : ℂ) * ((Real.sqrt ε : ℝ) : ℂ) = (ε : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hε.le
  have hi : ((Real.sqrt ε : ℝ) : ℂ)⁻¹ * ((Real.sqrt ε : ℝ) : ℂ)⁻¹ = (ε : ℂ)⁻¹ := by
    rw [← mul_inv, hsq]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pptTester, swappedPairKet, partialTransposeRef_apply, pureState,
      Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_three,
      Matrix.diagonal, Prod.mk.injEq, Complex.ofReal_inv, hsq, hi, inv_mul_cancel₀ hs, mul_inv_cancel₀ hs]

/-- The tester has positive partial transpose, including at the
non-entangled parameter ε = 1. -/
theorem pptTester_partialTranspose_posSemidef {ε : ℝ} (hε : 0 < ε) :
    (partialTransposeRef (pptTester ε)).PosSemidef := by
  rw [partialTranspose_pptTester_eq hε]
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.diagonal
    intro p
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _

set_option maxHeartbeats 2000000 in
/-- The trace in Eq. (12), in the unnormalized Choi convention. -/
theorem pptTester_witness_trace (a b c ε : ℝ) :
    (circulantWitness a b c * pptTester ε).trace.re = 3 * (a - 2 + b * ε + c * ε⁻¹) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, circulantWitness, pptTester, Matrix.add_apply, Matrix.vecMulVec_apply,
    pureState, Matrix.diagonal, Prod.mk.injEq]
  norm_num [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.add_re, Complex.sub_re]
  ring

private def diagonalDifference (i : Fin 3) (p : QutritPair) : ℂ :=
  (if p = (i, i) then 1 else 0) - (if p = (i + 1, i + 1) then 1 else 0)

set_option maxHeartbeats 2000000 in
private theorem witness_selfDual_eq {a b : ℝ} (h : a + 2 * b = 2) :
    circulantWitness a b b =
      ((a / 2 : ℝ) : ℂ) • (∑ i : Fin 3, pureState (diagonalDifference i)) +
        (b : ℂ) • partialTransposeRef (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := Fin 3)) := by
  have hC : (a : ℂ) + 2 * (b : ℂ) = 2 := by exact_mod_cast h
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [circulantWitness, diagonalDifference, QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, partialTransposeRef_apply, pureState,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_three,
      Prod.mk.injEq] <;>
    linear_combination hC / 2

/-- On the normalized parameter plane the stated Choi matrix has a
positive-plus-partial-transpose decomposition exactly when b = c. -/
theorem circulantWitness_decomposable_iff {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hplane : a + b + c = 2) :
    (∃ P Q : Matrix QutritPair QutritPair ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      circulantWitness a b c = P + partialTransposeRef Q) ↔ b = c := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hW⟩
    by_contra hne
    have hex : ∃ ε : ℝ, 0 < ε ∧ a - 2 + b * ε + c * ε⁻¹ < 0 := by
      by_cases hb0 : b = 0
      · have hc' : 0 < c := lt_of_le_of_ne hc (by simpa [hb0] using hne)
        refine ⟨2, by norm_num, ?_⟩
        norm_num [hb0] at hplane ⊢
        linarith
      · have hb' := lt_of_le_of_ne hb (fun h => hb0 h.symm)
        have hbc : 0 < b + c := add_pos_of_pos_of_nonneg hb' hc
        let ε := (b + c) / (2 * b)
        have hε : 0 < ε := div_pos hbc (by positivity)
        refine ⟨ε, hε, ?_⟩
        have hscore : a - 2 + b * ε + c * ε⁻¹ = -(b - c) ^ 2 / (2 * (b + c)) := by
          have heq : a = 2 - b - c := by linarith
          rw [heq]
          dsimp [ε]
          field_simp
          ring
        rw [hscore]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
          (by positivity)
    obtain ⟨ε, hε, hscore⟩ := hex
    have hnonneg :=
      Concepts.Separability.Decomposable.trace_nonnegative_of_ppt hP hQ
        (pptTester_posSemidef hε) (pptTester_partialTranspose_posSemidef hε)
    rw [← hW] at hnonneg
    have hreal := (Complex.nonneg_iff.mp hnonneg).1
    rw [pptTester_witness_trace] at hreal
    linarith
  · intro he
    subst c
    let P := ((a / 2 : ℝ) : ℂ) • (∑ i : Fin 3, pureState (diagonalDifference i))
    let Q := (b : ℂ) • (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := Fin 3))
    have hP : P.PosSemidef :=
      (Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _).smul
        (Complex.zero_le_real.mpr (by positivity))
    have hQ : Q.PosSemidef := one_sub_flip_posSemidef.smul (Complex.zero_le_real.mpr hb)
    refine ⟨P, Q, hP, hQ, ?_⟩
    rw [witness_selfDual_eq (by linarith : a + 2 * b = 2)]
    change P + (b : ℂ) • partialTransposeRef (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := Fin 3)) =
      P + partialTransposeRef Q
    congr 1

end QatlibQuantumEntanglement.Papers.QutritWitness11
