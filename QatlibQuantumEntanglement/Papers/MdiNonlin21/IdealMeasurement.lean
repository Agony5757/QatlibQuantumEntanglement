module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.LocalOutcome
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement

/-!
# Ideal maximally entangled outcomes

The two ideal outcome projections give the actual joint probabilities
and the scaled nonlinear functional of Eq. (6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped Kronecker ComplexOrder

variable {D E : ℕ}

/-- The matrix entries of the joint maximally entangled outcome
projection on a trusted input and an equally sized share. -/
noncomputable def bellOutcome (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (D : ℂ)⁻¹ else 0

/-- For ideal maximally entangled outcome projections, the joint
probability is the corresponding trusted-input expectation divided by
the product of the two local dimensions. The shared matrix is arbitrary. -/
theorem jointOutcomeProbability_bell (τ : Operator D) (ν : Operator E)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    jointOutcomeProbability (bellOutcome D) (bellOutcome E) τ ρ ν =
      expectation ρ (τ.transpose ⊗ₖ ν.transpose) / ((D : ℝ) * (E : ℝ)) := by
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.jointOutcomeProbability_bell τ ν ρ

/-- The ideal outcome is the projector onto the normalized vector
whose equal-index amplitudes are the inverse square root of dimension. -/
theorem bellOutcome_normalized_projector (D : ℕ) [NeZero D] :
    ∃ ψ : QState (Fin D × Fin D), Normalized ψ ∧ bellOutcome D = outerProduct ψ := by
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.bellOutcome_normalized_projector D

/-- The ideal reference probability has the scale stated immediately
before Eq. (6) for a trace-one shared state. -/
theorem bell_reference_scale [NeZero D] [NeZero E]
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : ρ.trace = 1) :
    (D : ℝ) * (E : ℝ) *
      jointOutcomeProbability (bellOutcome D) (bellOutcome E)
        ((D : ℂ)⁻¹ • (1 : Operator D)) ρ ((E : ℂ)⁻¹ • (1 : Operator E)) =
      ((D : ℝ) * (E : ℝ))⁻¹ := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hE : (E : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne E
  rw [jointOutcomeProbability_bell]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, expectation, Matrix.mul_smul,
    trace_smul, hρ, smul_eq_mul, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_inv]
  field_simp

/-- Under the two ideal projections, the measured payoff is Eq. (6):
inverse dimension product times the nonlinear witness functional. -/
theorem idealOutcome_payoff_eq_functional {S : Type*} [Fintype S] [NeZero D] [NeZero E]
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : ρ.trace = 1)
    (τ : S → Operator D) (ν : S → Operator E) (α β γ : S → ℝ) (s : ℝ) (hs : s ≠ 0) :
    let k := (D : ℝ) * (E : ℝ) *
      jointOutcomeProbability (bellOutcome D) (bellOutcome E)
        ((D : ℂ)⁻¹ • (1 : Operator D)) ρ ((E : ℂ)⁻¹ • (1 : Operator E))
    let T j := (τ j).transpose ⊗ₖ (ν j).transpose
    payoff s k (fun j => jointOutcomeProbability (bellOutcome D) (bellOutcome E) (τ j) ρ (ν j))
        α β γ =
      ((D : ℝ) * (E : ℝ))⁻¹ * functional s ρ (∑ j, (α j : ℂ) • T j)
        (∑ j, (β j : ℂ) • T j) (∑ j, (γ j : ℂ) • T j) := by
  dsimp only
  rw [bell_reference_scale ρ hρ]
  simp_rw [jointOutcomeProbability_bell, div_eq_inv_mul]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hE : (E : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne E
  exact payoff_eq_scaled_of_expectations ρ _ α β γ s _ hs (inv_ne_zero (mul_ne_zero hD hE))

/-- An ideal joint measurement gives a negative payoff exactly when
the corresponding nonlinear functional detects the shared state. -/
theorem idealOutcome_payoff_negative_iff {S : Type*} [Fintype S] [NeZero D] [NeZero E]
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : ρ.trace = 1)
    (τ : S → Operator D) (ν : S → Operator E) (α β γ : S → ℝ) (s : ℝ) (hs : s ≠ 0) :
    let k := (D : ℝ) * (E : ℝ) *
      jointOutcomeProbability (bellOutcome D) (bellOutcome E)
        ((D : ℂ)⁻¹ • (1 : Operator D)) ρ ((E : ℂ)⁻¹ • (1 : Operator E))
    let T j := (τ j).transpose ⊗ₖ (ν j).transpose
    payoff s k (fun j => jointOutcomeProbability (bellOutcome D) (bellOutcome E) (τ j) ρ (ν j))
        α β γ < 0 ↔
      functional s ρ (∑ j, (α j : ℂ) • T j) (∑ j, (β j : ℂ) • T j)
        (∑ j, (γ j : ℂ) • T j) < 0 := by
  dsimp only
  rw [idealOutcome_payoff_eq_functional ρ hρ τ ν α β γ s hs]
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E)
  have hp : 0 < ((D : ℝ) * (E : ℝ))⁻¹ := inv_pos.mpr (mul_pos hD hE)
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hp.le hn)) h
  · exact mul_neg_of_pos_of_neg hp

end QatlibQuantumEntanglement.Papers.MdiNonlin21
