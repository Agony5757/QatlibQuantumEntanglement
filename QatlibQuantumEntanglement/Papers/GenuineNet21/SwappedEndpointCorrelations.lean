module

public import QatlibQuantumEntanglement.Papers.SwapMeasure18.SwappedBellAmplitudes
public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ideal bilocal conditional endpoint correlators

ArXiv:2105.12341v1, Eqs. (8)–(13).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GenuineNet21

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers.FullBloch25 (observable)
open QatlibQuantumEntanglement.Papers.SwapMeasure18

/-- The four real Bell vectors labeled by the conditional signs of
Eqs. (12)–(13). The second bit selects the equal or unequal branch. -/
noncomputable def bell (b₁ b₂ : Bool) (p : Fin 2 × Fin 2) : ℂ :=
  if (p.1 == p.2) = !b₂ then
    ((if b₁ ∧ p.1 = 1 then -1 else 1) * (Real.sqrt 2)⁻¹ : ℝ)
  else 0

/-- The common endpoint observable at each binary input. -/
noncomputable def detector (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  observable ![(Real.sqrt 2)⁻¹, 0, (if x then -1 else 1) * (Real.sqrt 2)⁻¹]

/-- Each of Bob's four ideal outcomes has probability one quarter for
the two independent Bell sources. -/
theorem middle_outcome_probability (b₁ b₂ : Bool) :
    (∑ p : Fin 2 × Fin 2, Complex.normSq (conditioned (bell b₁ b₂) p.1 p.2)) = 1/4 := by
  apply qubit_probability
  have hs : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases b₁ <;> cases b₂ <;>
    norm_num [bell, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_ofReal, ← pow_two, hs]

/-- Contracting the two source vectors with Bob's Bell vector gives
the corresponding real Bell vector times one half on the endpoints. -/
theorem endpoint_vector (b₁ b₂ : Bool) (a c : Fin 2) :
    conditioned (bell b₁ b₂) a c = (1/2 : ℂ) * bell b₁ b₂ (a,c) := by
  rw [conditioned_eq]
  have h : star (bell b₁ b₂ (a,c)) = bell b₁ b₂ (a,c) := by
    unfold bell
    split <;> simp
  rw [h, mul_comm]
  norm_num

/-- The conditional endpoint pair has the exact four correlators in
Eqs. (12)–(13). -/
theorem conditional_score (b₁ b₂ x z : Bool) :
    (pureState (bell b₁ b₂) * (detector x ⊗ₖ detector z)).trace.re =
      if (x == z) = (b₁ == b₂) then (if b₁ then -1 else 1) else 0 := by
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hfour : (Real.sqrt 2)^4 = 4 := by
    calc
      _ = ((Real.sqrt 2)^2)^2 := by ring
      _ = _ := by norm_num [hsq]
  cases b₁ <;> cases b₂ <;> cases x <;> cases z <;>
    norm_num [bell, detector, pureState, observable, Matrix.vecMulVec_apply,
      Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re] <;>
    nlinarith only [hfour]

/-- Both endpoint marginals vanish for each middle outcome. -/
theorem conditional_zero_marginals (b₁ b₂ x z : Bool) :
    (pureState (bell b₁ b₂) * (detector x ⊗ₖ 1)).trace.re = 0 ∧
      (pureState (bell b₁ b₂) * (1 ⊗ₖ detector z)).trace.re = 0 := by
  cases b₁ <;> cases b₂ <;> cases x <;> cases z <;>
    norm_num [bell, detector, pureState, observable, Matrix.vecMulVec_apply,
      Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re]

end QatlibQuantumEntanglement.Papers.GenuineNet21
