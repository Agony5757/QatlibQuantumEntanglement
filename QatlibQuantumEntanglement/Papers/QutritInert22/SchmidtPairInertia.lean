module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Schmidt-coordinate eigenvectors for partial transpose

Feng, Chen, Xu and Shen, arXiv:2204.09252v1, the pure-state cases of
Theorems 16–17 and the partial transpose inertia model.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QutritInert22

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The pure state in the finite correlated Schmidt basis. -/
def schmidt (s : I → ℝ) (ij : I × I) : ℂ := if ij.1 = ij.2 then (s ij.1 : ℂ) else 0

/-- The partial transpose exchanges computational indices and
multiplies by the pair of Schmidt coefficients. -/
theorem schmidt_partialTranspose_mulVec (s : I → ℝ) (v : I × I → ℂ) :
    partialTransposeRef (pureState (schmidt s)) *ᵥ v =
      fun ij => (s ij.1 : ℂ) * (s ij.2 : ℂ) * v ij.swap := by
  funext ij
  rcases ij with ⟨i,j⟩
  simp [Matrix.mulVec, dotProduct, partialTransposeRef_apply, pureState, Matrix.vecMulVec_apply,
    schmidt, Fintype.sum_prod_type, apply_ite, mul_comm]

private theorem action_single (s : I → ℝ) (ij : I × I) :
    partialTransposeRef (pureState (schmidt s)) *ᵥ Pi.single ij 1 =
      ((s ij.1 : ℂ) * (s ij.2 : ℂ)) • Pi.single ij.swap 1 := by
  rw [schmidt_partialTranspose_mulVec]
  funext p
  by_cases hp : p = ij.swap
  · subst p
    simp [mul_comm]
  · have hn : p.swap ≠ ij := fun h => hp (Prod.swap_eq_iff_eq_swap.mp h)
    simp [hp, hn]

/-- Every correlated index supplies the diagonal square eigenvalue. -/
theorem diagonal_eigenvector (s : I → ℝ) (i : I) :
    partialTransposeRef (pureState (schmidt s)) *ᵥ Pi.single (i,i) 1 =
      ((s i : ℂ) ^ 2) • Pi.single (i,i) 1 := by
  simpa only [pow_two, Prod.swap_prod_mk] using action_single s (i,i)

/-- Each symmetric off-diagonal pair supplies the positive-sign product eigenvalue. -/
theorem symmetric_pair_eigenvector (s : I → ℝ) (p : I × I) :
    partialTransposeRef (pureState (schmidt s)) *ᵥ (Pi.single p 1 + Pi.single p.swap 1) =
      ((s p.1 : ℂ) * (s p.2 : ℂ)) • (Pi.single p 1 + Pi.single p.swap 1) := by
  rw [Matrix.mulVec_add, action_single, action_single, smul_add, Prod.swap_swap]
  simp [mul_comm, add_comm]

/-- Each antisymmetric off-diagonal pair supplies the negative-sign product eigenvalue. -/
theorem antisymmetric_pair_eigenvector (s : I → ℝ) (p : I × I) :
    partialTransposeRef (pureState (schmidt s)) *ᵥ (Pi.single p 1 - Pi.single p.swap 1) =
      (-((s p.1 : ℂ) * (s p.2 : ℂ))) • (Pi.single p 1 - Pi.single p.swap 1) := by
  rw [Matrix.mulVec_sub, action_single, action_single, smul_sub, Prod.swap_swap]
  simp [mul_comm, neg_smul, sub_eq_add_neg, add_comm]

private def qutritPairs : Fin 3 → Fin 3 × Fin 3 := ![(0,1), (0,2), (1,2)]

/-- In full Schmidt rank on two qutrits, the three unordered pairs
supply three independent negative eigenvectors. -/
theorem qutrit_three_independent_negative_eigenvectors (s : Fin 3 → ℝ) (h : ∀ i, 0 < s i) :
    ∃ v : Fin 3 → (Fin 3 × Fin 3 → ℂ), LinearIndependent ℂ v ∧
      ∀ i, ∃ e : ℝ, e < 0 ∧ partialTransposeRef (pureState (schmidt s)) *ᵥ v i = (e : ℂ) • v i := by
  let v : Fin 3 → (Fin 3 × Fin 3 → ℂ) := fun i =>
    Pi.single (qutritPairs i) 1 - Pi.single (qutritPairs i).swap 1
  refine ⟨v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hi := congrFun hf (qutritPairs i)
    fin_cases i <;> simpa [v, qutritPairs, Fin.sum_univ_three, Pi.single_apply, Prod.mk.injEq,
      Fin.reduceFinMk] using hi
  · intro i
    refine ⟨-(s (qutritPairs i).1 * s (qutritPairs i).2), neg_neg_of_pos (mul_pos (h _) (h _)), ?_⟩
    simpa [v, Complex.ofReal_neg, Complex.ofReal_mul] using
      antisymmetric_pair_eigenvector s (qutritPairs i)

end QatlibQuantumEntanglement.Papers.QutritInert22
