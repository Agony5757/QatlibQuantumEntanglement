module

public import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
import Mathlib.Tactic.Positivity

/-!
# Linear measurement-device-independent witness scores

Branciard, Rosset, Liang and Gisin, arXiv:1210.8037v2,
Eqs. (1)–(7). Arbitrary positive local outcome operators preserve
the separable bound, and ideal local Bell projections reproduce the
original witness's sign.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiWitness12

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
open scoped ComplexOrder Kronecker

variable {D E : ℕ} {S I : Type*} [Fintype S] [Fintype I]

/-- The finite linear score in Eq. (1) for the chosen outcome at each side. -/
noncomputable def score (β : S → ℝ) (p : S → ℝ) : ℝ :=
  ∑ j, β j * p j

private theorem score_expectation {N : Type*} [Fintype N] (ρ : Matrix N N ℂ)
    (β : S → ℝ) (T : S → Matrix N N ℂ) :
    score β (fun j => expectation ρ (T j)) = expectation ρ (∑ j, (β j : ℂ) • T j) := by
  simp [score, expectation, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum]

/-- The separable bound of Eq. (5) for arbitrary positive local
outcome operators acting on trusted inputs and the local shares. -/
theorem score_nonnegative_of_separable_decomposition
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (β : S → ℝ) (τ : S → Operator D) (ν : S → Operator E)
    (W : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (hσ : ∀ i, (σ i).PosSemidef) (hω : ∀ i, (ω i).PosSemidef)
    (hW : ∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose) = W)
    (hpos : ∀ F, IsSeparable F → 0 ≤ expectation F W) :
    0 ≤ score β (fun j => jointOutcomeProbability M N (τ j)
      (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) (ν j)) := by
  simp_rw [jointOutcomeProbability_eq_effective]
  rw [score_expectation, hW]
  exact hpos _ (effective_separable _ _ _ hp
    (fun i => localOutcomeEffect_posSemidef M _ hM (hσ i))
    (fun i => localOutcomeEffect_posSemidef N _ hN (hω i)))

/-- Under the ideal local projections, Eq. (7) is the original witness
expectation divided by the product of the local dimensions. -/
theorem ideal_score_eq_expectation
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (β : S → ℝ) (τ : S → Operator D) (ν : S → Operator E)
    (W : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hW : ∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose) = W) :
    score β (fun j => jointOutcomeProbability (bellOutcome D) (bellOutcome E) (τ j) ρ (ν j)) =
      expectation ρ W / (D * E : ℝ) := by
  rw [← hW, ← score_expectation]
  simp_rw [score, jointOutcomeProbability_bell, ← mul_div_assoc, Finset.sum_div]

/-- In nonempty local dimensions, an ideal linear score is negative
exactly when the supplied witness detects the shared state. -/
theorem ideal_score_negative_iff [NeZero D] [NeZero E]
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (β : S → ℝ) (τ : S → Operator D) (ν : S → Operator E)
    (W : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hW : ∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose) = W) :
    score β (fun j => jointOutcomeProbability (bellOutcome D) (bellOutcome E) (τ j) ρ (ν j)) < 0 ↔
      expectation ρ W < 0 := by
  rw [ideal_score_eq_expectation ρ β τ ν W hW]
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E)
  have h : 0 < (D * E : ℝ) := mul_pos hD hE
  rw [div_lt_iff₀ h, zero_mul]

end QatlibQuantumEntanglement.Papers.MdiWitness12
