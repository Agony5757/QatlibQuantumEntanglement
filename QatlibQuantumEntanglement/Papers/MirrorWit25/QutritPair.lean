module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The qutrit mirrored pair and its detecting PPT states

Chruściński, Bera, Bae and Hiesmayr, arXiv:2503.04158v1, Eqs. (14)–(16). The two explicit
density matrices have positive semidefinite Gram decompositions
before and after partial transpose.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MirrorWit25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder Kronecker

local notation "Label" => (Fin 3 × Fin 3)
local notation "Op" => Matrix Label Label ℂ

/-- The cyclic difference of the two qutrit labels, from zero through two. -/
def difference (p : Label) : ℕ := (p.2.val + (3 - p.1.val)) % 3

/-- The first matrix in Eq. (14), indexed by the two qutrit basis labels. -/
def firstWitness : Op :=
  Matrix.of fun p q =>
    if difference p = difference q then
      if difference p = 0 then if p = q then 0 else 1
      else if p = q then 3 else -2
    else 0

/-- The second matrix in Eq. (14), which reflects the first about twice
the identity. -/
def secondWitness : Op := (4 : ℂ) • 1 - firstWitness

/-- The reflection identity for the matrices printed in Eq. (14). -/
theorem witness_sum : firstWitness + secondWitness = (4 : ℂ) • (1 : Op) := by
  simp [secondWitness]

/-- The first matrix in Eq. (15), before dividing by fifteen. -/
def rawFirst : Op :=
  Matrix.of fun p q =>
    if difference p = difference q then
      if difference p = 0 then if p = q then 3 else 0 else 1
    else 0

/-- The second matrix in Eq. (15), before dividing by fifteen. -/
def rawSecond : Op :=
  Matrix.of fun p q =>
    if difference p = difference q then
      if difference p = 0 then 1 else if p = q then 2 else -1
    else 0

/-- The first normalized input in Eq. (15). -/
noncomputable def firstState : Op := (15⁻¹ : ℂ) • rawFirst

/-- The second normalized input in Eq. (15). -/
noncomputable def secondState : Op := (15⁻¹ : ℂ) • rawSecond

private def ket (p q : Label) : ℂ := if q = p then 1 else 0
private def orbit (d : ℕ) (p : Label) : ℂ := if difference p = d then 1 else 0
private def gram (v : Label → ℂ) : Op := Matrix.vecMulVec v (star v)

private theorem posSemidef_gram (v : Label → ℂ) : (gram v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

private def companion (r : Fin 3) : Label := (r + 1, r + 2)

set_option maxHeartbeats 950000 in
private theorem rawFirst_pos : rawFirst.PosSemidef := by
  have h :
      rawFirst = (∑ r : Fin 3, (3 : ℂ) • gram (ket (r, r))) + gram (orbit 1) + gram (orbit 2) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [rawFirst, gram, ket, orbit, difference, Matrix.vecMulVec_apply, Matrix.sum_apply,
        Fin.sum_univ_three, Prod.mk.injEq]
  rw [h]
  exact ((Matrix.posSemidef_sum _ fun i _ =>
    (posSemidef_gram (ket (i, i))).smul (by norm_num [Complex.le_def])).add
      (posSemidef_gram _)).add (posSemidef_gram _)

private def cycleDifference (d r : Fin 3) : Label → ℂ :=
  ket (r, r + d) - ket (r + 1, r + 1 + d)

set_option maxHeartbeats 950000 in
private theorem rawSecond_pos : rawSecond.PosSemidef := by
  have h : rawSecond = gram (orbit 0) +
      ∑ r : Fin 3, (gram (cycleDifference 1 r) + gram (cycleDifference 2 r)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [rawSecond, gram, ket, orbit, difference, cycleDifference, Matrix.vecMulVec_apply,
        Matrix.sum_apply, Fin.sum_univ_three, Prod.mk.injEq]
  rw [h]
  exact (posSemidef_gram _).add (Matrix.posSemidef_sum _ fun _ _ =>
    (posSemidef_gram _).add (posSemidef_gram _))

set_option maxHeartbeats 950000 in
private theorem rawFirst_pt_pos : (partialTransposeRef rawFirst).PosSemidef := by
  have h : partialTransposeRef rawFirst = ∑ r : Fin 3,
      (gram (ket (r, r) + ket (companion r)) + gram (ket (r, r) + ket (companion r).swap) +
        gram (ket (r, r))) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [partialTransposeRef_apply, rawFirst, gram, ket, companion, difference,
        Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_three, Prod.mk.injEq]
  rw [h]
  exact Matrix.posSemidef_sum _ fun _ _ =>
    ((posSemidef_gram _).add (posSemidef_gram _)).add (posSemidef_gram _)

set_option maxHeartbeats 950000 in
private theorem rawSecond_pt_pos : (partialTransposeRef rawSecond).PosSemidef := by
  have h : partialTransposeRef rawSecond = ∑ r : Fin 3,
      (gram (ket (r, r) - ket (companion r) - ket (companion r).swap) +
        gram (ket (companion r)) + gram (ket (companion r).swap)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [partialTransposeRef_apply, rawSecond, gram, ket, companion, difference,
        Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_three, Prod.mk.injEq]
  rw [h]
  exact Matrix.posSemidef_sum _ fun _ _ =>
    ((posSemidef_gram _).add (posSemidef_gram _)).add (posSemidef_gram _)

private theorem partialTranspose_smul (x : ℂ) (X : Op) :
    partialTransposeRef (x • X) = x • partialTransposeRef X := rfl

/-- The first density operator in Eq. (15) is positive, trace one and PPT. -/
theorem firstState_ppt :
    firstState.PosSemidef ∧ firstState.trace = 1 ∧ (partialTransposeRef firstState).PosSemidef := by
  refine ⟨rawFirst_pos.smul (by norm_num [Complex.le_def]), ?_, ?_⟩
  · norm_num [firstState, rawFirst, difference, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_three, Prod.mk.injEq]
  · rw [firstState, partialTranspose_smul]
    exact rawFirst_pt_pos.smul (by norm_num [Complex.le_def])

/-- The second density operator in Eq. (15) is positive, trace one and PPT. -/
theorem secondState_ppt :
    secondState.PosSemidef ∧ secondState.trace = 1 ∧ (partialTransposeRef secondState).PosSemidef := by
  refine ⟨rawSecond_pos.smul (by norm_num [Complex.le_def]), ?_, ?_⟩
  · norm_num [secondState, rawSecond, difference, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_three, Prod.mk.injEq]
  · rw [secondState, partialTranspose_smul]
    exact rawSecond_pt_pos.smul (by norm_num [Complex.le_def])

/-- Equation (16) gives strict negative expectation for both members of
the reflected pair on their respective PPT density operators. -/
theorem mirrored_pair_expectations :
    (firstWitness * firstState).trace = -2 / 5 ∧
      (secondWitness * secondState).trace = -2 / 5 := by
  constructor <;>
    norm_num [firstState, secondState, firstWitness, secondWitness, rawFirst, rawSecond,
      difference, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.one_apply, Prod.mk.injEq]

private theorem not_decomposable_of_ppt_expectation {W ρ : Op} (hρ : ρ.PosSemidef)
    (hpt : (partialTransposeRef ρ).PosSemidef) (hneg : (W * ρ).trace.re < 0) :
    ¬ ∃ P Q, P.PosSemidef ∧ Q.PosSemidef ∧ W = P + partialTransposeRef Q := by
  rintro ⟨P, Q, hP, hQ, rfl⟩
  have hQρ : 0 ≤ (partialTransposeRef Q * ρ).trace := by
    rw [← trace_mul_partialTranspose, partialTransposeRef_involutive]
    exact trace_mul_posSemidef_nonneg hQ hpt
  have h := add_nonneg (trace_mul_posSemidef_nonneg hP hρ) hQρ
  rw [add_mul, Matrix.trace_add] at hneg
  exact (not_lt_of_ge ((Complex.le_def.mp h).1)) hneg

/-- Both matrices in Eq. (14) fail to decompose as a positive operator
plus the partial transpose of a positive operator. -/
theorem mirrored_pair_not_decomposable :
    (¬ ∃ P Q, P.PosSemidef ∧ Q.PosSemidef ∧ firstWitness = P + partialTransposeRef Q) ∧
      (¬ ∃ P Q, P.PosSemidef ∧ Q.PosSemidef ∧ secondWitness = P + partialTransposeRef Q) := by
  obtain ⟨hfirst, hsecond⟩ := mirrored_pair_expectations
  exact ⟨not_decomposable_of_ppt_expectation firstState_ppt.1 firstState_ppt.2.2
      (by rw [hfirst]; norm_num [Complex.div_re]),
    not_decomposable_of_ppt_expectation secondState_ppt.1 secondState_ppt.2.2
      (by rw [hsecond]; norm_num [Complex.div_re])⟩

end QatlibQuantumEntanglement.Papers.MirrorWit25
