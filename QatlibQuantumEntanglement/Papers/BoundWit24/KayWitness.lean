module

public import QatlibQuantumEntanglement.Papers.BoundWit24.PartialTransposes
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# The Kay witness expectation

The normalized state of Eq. (7) and the witness of Eq. (8) give an exact
linear expectation as a function of the two angular coefficients.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundWit24

open Matrix
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis
open scoped Kronecker

private theorem kayMatrix_apply (a : ℝ) (p q : Bool × (Bool × Bool)) :
    kayMatrix a p q =
      if q = p then
        ((kayDiagonal a (if p.1 then flipPair p.2 else p.2) / (8 + 8 * a) : ℝ) : ℂ)
      else if q = (!p.1, !p.2.1, !p.2.2) then
        ((kayAntidiagonal (if p.1 then flipPair p.2 else p.2) / (8 + 8 * a) : ℝ) : ℂ)
      else 0 := by
  rcases p with ⟨b, x, y⟩
  by_cases hdiag : q = (b, x, y)
  · subst q
    rw [ite_eq_left rfl]
    cases b
    · simpa [pairIndex] using kayMatrix_pair_entry a (x, y) false false
    · simpa [pairIndex, flipPair] using kayMatrix_pair_entry a (!x, !y) true true
  by_cases hanti : q = (!b, !x, !y)
  · subst q
    rw [ite_eq_right hdiag, ite_eq_left rfl]
    cases b
    · simpa [pairIndex, flipPair] using kayMatrix_pair_entry a (x, y) false true
    · simpa [pairIndex, flipPair] using kayMatrix_pair_entry a (!x, !y) true false
  · rw [ite_eq_right hdiag, ite_eq_right hanti]
    exact ghzMixture_apply_eq_zero (kayWeights a) _ _ (Ne.symm hdiag) hanti

/-- The linear witness matrix of Eq. (8), using the cosine and sine as
separate real arguments. -/
noncomputable def kayWitness (c s : ℝ) :
    Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ :=
  let Y : Matrix Bool Bool ℂ := Complex.I • (PauliX * PauliZ)
  1 - ((1 : Matrix Bool Bool ℂ) ⊗ₖ (PauliZ ⊗ₖ PauliZ)) +
    (c : ℂ) • (PauliX ⊗ₖ (Y ⊗ₖ Y) - PauliX ⊗ₖ (PauliX ⊗ₖ PauliX)) +
    (s : ℂ) • (Y ⊗ₖ (Y ⊗ₖ PauliX) - Y ⊗ₖ (PauliX ⊗ₖ Y))

set_option maxHeartbeats 3000000 in
/-- The exact linear expectation on the normalized Kay family. -/
theorem kayWitness_expectation (a c s : ℝ) (ha : -1 < a) :
    (kayWitness c s * kayMatrix a).trace =
      (((a - 2 * (c + s)) / (1 + a) : ℝ) : ℂ) := by
  have h₁ : 1 + a ≠ 0 := by linarith
  have h₈ : 8 + 8 * a ≠ 0 := by linarith
  have h₁c : 1 + (a : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₈c : 8 + 8 * (a : ℂ) ≠ 0 := by exact_mod_cast h₈
  norm_num [kayWitness, Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply, PauliX,
    PauliZ, permMatrix, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, kayMatrix_apply, flipPair, kayDiagonal, kayAntidiagonal, Complex.I_mul_I]
  field_simp [h₁c, h₈c]
  ring

/-- At θ = π/4, the linear expectation is strictly negative on the
PPT part of the Kay family with a < 2√2. -/
theorem kayWitness_pi_div_four_negative (a : ℝ) (ha : 2 ≤ a) (hupper : a < 2 * Real.sqrt 2) :
    (kayWitness (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) * kayMatrix a).trace.re < 0 := by
  rw [kayWitness_expectation a _ _ (by linarith), Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Substituting the Kay coefficients in the printed Eq. (5). -/
noncomputable def kayPrintedAngleCoefficient (a : ℝ) : ℝ :=
  -((-2 / (1 + a)) * (a / (1 + a))) / ((-2 / (1 + a)) ^ 2 + (-2 / (1 + a)) ^ 2)

/-- The printed Eq. (5) coefficients for the Kay example give zero
expectation in Eq. (8). -/
theorem kayWitness_printed_equation5_eq_zero (a : ℝ) (ha : -1 < a) :
    (kayWitness (kayPrintedAngleCoefficient a) (kayPrintedAngleCoefficient a) *
      kayMatrix a).trace = 0 := by
  have hd : (1 + a) ≠ 0 := by linarith
  rw [kayWitness_expectation a _ _ ha]
  suffices h : kayPrintedAngleCoefficient a = a / 4 by
    rw [h]
    have hz : a - 2 * (a / 4 + a / 4) = 0 := by ring
    simp [hz]
  unfold kayPrintedAngleCoefficient
  field_simp [hd]
  ring

end QatlibQuantumEntanglement.Papers.BoundWit24
