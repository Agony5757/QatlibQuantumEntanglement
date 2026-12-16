module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The partial-transpose inertia of a two-qubit Schmidt state

Shen, Chen and Zhao, arXiv:2007.13041v2, Lemma 4 and the two-qubit inertia in Theorem 6.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitnessInert20

open Matrix Polynomial
open Qatlib.Foundations.PPTMatrix.OperatorCones

private abbrev Q := Fin 2 × Fin 2

/-- The coefficient vector (s|00⟩+t|11⟩) in a two-qubit Schmidt basis. -/
def pairSchmidt (s t : ℝ) (i : Fin 2 × Fin 2) : ℂ :=
  if i = (0, 0) then (s : ℂ) else if i = (1, 1) then (t : ℂ) else 0

private def eigenColumns : Matrix Q Q ℂ :=
  Matrix.of fun i j => if i.1 = i.2 then (if i = j then 1 else 0)
    else if j.1 = j.2 then 0 else if i = (1, 0) ∧ j = (1, 0) then -1 else 1

private noncomputable def inverseColumns : Matrix Q Q ℂ :=
  Matrix.of fun i j => if i.1 = i.2 then (if i = j then 1 else 0)
    else if j.1 = j.2 then 0 else if i = (1, 0) ∧ j = (1, 0) then -1 / 2 else 1 / 2

private def schmidtEigenvalues (s t : ℝ) (i : Q) : ℂ :=
  if i = (0, 0) then (s : ℂ) ^ 2 else if i = (0, 1) then (s : ℂ) * t
  else if i = (1, 0) then -((s : ℂ) * t) else (t : ℂ) ^ 2

private theorem inverseColumns_mul :
    inverseColumns * eigenColumns = (1 : Matrix Q Q ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [eigenColumns, inverseColumns, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]

private theorem partialSchmidt_diagonalization (s t : ℝ) :
    partialTransposeRef (pureState (pairSchmidt s t)) =
      eigenColumns * diagonal (schmidtEigenvalues s t) * inverseColumns := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [eigenColumns, inverseColumns, schmidtEigenvalues, pairSchmidt, partialTransposeRef_apply,
      pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq] <;> ring

/-- The exact characteristic polynomial gives inertia (1,0,3)
when both Schmidt coefficients are positive. -/
theorem partialSchmidt_charpoly (s t : ℝ) :
    (partialTransposeRef (pureState (pairSchmidt s t))).charpoly =
      (X - C ((s : ℂ) ^ 2)) * (X - C ((s : ℂ) * t)) *
        (X - C (-((s : ℂ) * t))) * (X - C ((t : ℂ) ^ 2)) := by
  rw [partialSchmidt_diagonalization, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    inverseColumns_mul, Matrix.one_mul, Matrix.charpoly_diagonal]
  simp [Fintype.prod_prod_type, Fin.prod_univ_two, schmidtEigenvalues, mul_assoc]

/-- The four eigenvalues counted with multiplicity for a pure
two-qubit state in its Schmidt basis. -/
theorem partialSchmidt_roots (s t : ℝ) :
    (partialTransposeRef (pureState (pairSchmidt s t))).charpoly.roots =
      ({(s : ℂ) ^ 2, (s : ℂ) * t, -((s : ℂ) * t), (t : ℂ) ^ 2} : Multiset ℂ) := by
  rw [partialSchmidt_charpoly]
  let a : ℂ := (s : ℂ) ^ 2
  let b : ℂ := (s : ℂ) * t
  let c : ℂ := -b
  let d : ℂ := (t : ℂ) ^ 2
  let F (z : ℂ) : ℂ[X] := X - C z
  have hF (z : ℂ) : F z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  change (F a * F b * F c * F d).roots = a ::ₘ b ::ₘ c ::ₘ {d}
  have hab : F a * F b ≠ 0 := mul_ne_zero (hF a) (hF b)
  have habc : F a * F b * F c ≠ 0 := mul_ne_zero hab (hF c)
  rw [Polynomial.roots_mul (mul_ne_zero habc (hF d)), Polynomial.roots_mul habc,
    Polynomial.roots_mul hab]
  simp only [F, Polynomial.roots_X_sub_C, Multiset.cons_add, Multiset.singleton_add]

end QatlibQuantumEntanglement.Papers.WitnessInert20
