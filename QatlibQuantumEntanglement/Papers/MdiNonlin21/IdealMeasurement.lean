module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.LocalOutcome
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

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

private theorem sum_same_index {J R : Type*} [Fintype J] [DecidableEq J] [AddCommMonoid R]
    (f : J × J → R) :
    (∑ p, if p.1 = p.2 then f p else 0) = ∑ i, f (i, i) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_bell_support (f : (Fin D × Fin D) × (Fin E × Fin E) → ℂ) :
    (∑ p, if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then f p else 0) =
      ∑ p : Fin D × Fin E, f ((p.1, p.1), (p.2, p.2)) := by
  calc
    _ = ∑ p : Fin D × Fin D, ∑ q : Fin E × Fin E,
        if p.1 = p.2 ∧ q.1 = q.2 then f (p, q) else 0 := Fintype.sum_prod_type _
    _ = ∑ p : Fin D × Fin D,
        if p.1 = p.2 then ∑ q : Fin E × Fin E, if q.1 = q.2 then f (p, q) else 0 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2 <;> simp [h]
    _ = ∑ a : Fin D, ∑ b : Fin E, f ((a, a), (b, b)) := by
      rw [sum_same_index]
      simp_rw [sum_same_index]
    _ = _ := (Fintype.sum_prod_type
      (fun p : Fin D × Fin E => f ((p.1, p.1), (p.2, p.2)))).symm

private theorem bell_tensor_entry (p q : (Fin D × Fin D) × (Fin E × Fin E)) :
    (bellOutcome D ⊗ₖ bellOutcome E) p q =
      if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧ (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)
      then (D : ℂ)⁻¹ * (E : ℂ)⁻¹ else 0 := by
  by_cases h₁ : p.1.1 = p.1.2 <;> by_cases h₂ : p.2.1 = p.2.2 <;>
    by_cases h₃ : q.1.1 = q.1.2 <;> by_cases h₄ : q.2.1 = q.2.2 <;>
      simp [bellOutcome, h₁, h₂, h₃, h₄]

private theorem bell_trace_factor (τ : Operator D) (ν : Operator E)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    ((bellOutcome D ⊗ₖ bellOutcome E) * jointInput τ ρ ν).trace =
      ((D : ℂ)⁻¹ * (E : ℂ)⁻¹) * (ρ * (τ.transpose ⊗ₖ ν.transpose)).trace := by
  let c := (D : ℂ)⁻¹ * (E : ℂ)⁻¹
  let f p q := c * jointInput τ ρ ν q p
  let r (p : Fin D × Fin E) := ((p.1, p.1), (p.2, p.2))
  have hi p :
      (∑ q, if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧ (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)
        then f p q else 0) =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then ∑ q, f p (r q) else 0 := by
    by_cases h : p.1.1 = p.1.2 ∧ p.2.1 = p.2.2
    · simp only [h, true_and, ite_true]
      exact sum_bell_support _
    · simp [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bell_tensor_entry, ite_mul, zero_mul]
  change (∑ p, ∑ q, if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧
    (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2) then f p q else 0) = _
  simp only [hi]
  rw [sum_bell_support]
  simp only [f, r, jointInput, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  dsimp [c]
  ring

/-- For ideal maximally entangled outcome projections, the joint
probability is the corresponding trusted-input expectation divided by
the product of the two local dimensions. The shared matrix is arbitrary. -/
theorem jointOutcomeProbability_bell (τ : Operator D) (ν : Operator E)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    jointOutcomeProbability (bellOutcome D) (bellOutcome E) τ ρ ν =
      expectation ρ (τ.transpose ⊗ₖ ν.transpose) / ((D : ℝ) * (E : ℝ)) := by
  rw [jointOutcomeProbability, bell_trace_factor]
  simp only [expectation, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm, ← mul_inv, div_eq_mul_inv]

/-- The ideal outcome is the projector onto the normalized vector
whose equal-index amplitudes are the inverse square root of dimension. -/
theorem bellOutcome_normalized_projector (D : ℕ) [NeZero D] :
    ∃ ψ : QState (Fin D × Fin D), Normalized ψ ∧ bellOutcome D = outerProduct ψ := by
  let t : ℝ := (Real.sqrt D)⁻¹
  let ψ (p : Fin D × Fin D) : ℂ := if p.1 = p.2 then (t : ℂ) else 0
  have ht : t * t = (D : ℝ)⁻¹ := by
    unfold t
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  refine ⟨ψ, ?_, ?_⟩
  · unfold Normalized
    have hψ p : ‖ψ p‖ ^ 2 = if p.1 = p.2 then (D : ℝ)⁻¹ else 0 := by
      by_cases hp : p.1 = p.2
      · simpa [ψ, hp, Complex.norm_real, sq_abs, pow_two] using ht
      · simp [ψ, hp]
    simp only [hψ]
    rw [sum_same_index]
    simp [nsmul_eq_mul, mul_inv_cancel₀ hD]
  · ext p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
    · simp only [bellOutcome, Matrix.of_apply, outerProduct_apply, hp, hq, and_self, ite_true,
        ψ, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ht, Complex.ofReal_inv, Complex.ofReal_natCast]
    all_goals simp [bellOutcome, outerProduct_apply, ψ, hp, hq]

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
