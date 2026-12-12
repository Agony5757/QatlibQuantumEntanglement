module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.EffectiveOperator

/-!
# Nonlinear payoff after conditioning

Equations (2)–(5) of [SenEtAl2021] express the payoff in terms of
three expectation values and the reference outcome. The quadratic
terms scale by the square of the reference trace before division.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open scoped Kronecker

variable {T I S : Type*} [Fintype T] [Fintype I] [Fintype S]

/-- The real expectation value of `W` in the supplied operator `ρ`. -/
noncomputable def expectation (ρ W : Matrix T T ℂ) : ℝ := (ρ * W).trace.re

/-- The nonlinear functional in Eq. (2), parameterized by the squared
largest Schmidt coefficient `s` and the three witness operators. -/
noncomputable def functional (s : ℝ) (ρ W H A : Matrix T T ℂ) : ℝ :=
  expectation ρ W - (expectation ρ H ^ 2 + expectation ρ A ^ 2) / s

/-- The observed payoff in Eq. (3). The input `k` is the maximally mixed
reference probability multiplied by the product of the local dimensions. -/
noncomputable def payoff (s k : ℝ) (π α β γ : S → ℝ) : ℝ :=
  (∑ j, α j * π j) - ((∑ j, β j * π j) ^ 2 + (∑ j, γ j * π j) ^ 2) / (s * k)

private theorem expectation_smul (k : ℝ) (ρ W : Matrix T T ℂ) :
    expectation ((k : ℂ) • ρ) W = k * expectation ρ W := by
  rw [expectation, Matrix.smul_mul, trace_smul]
  simp [smul_eq_mul, Complex.mul_re, expectation]

private theorem expectation_weighted_sum (ρ : Matrix T T ℂ) (D : S → Matrix T T ℂ)
    (r : S → ℝ) :
    expectation ρ (∑ j, (r j : ℂ) • D j) = ∑ j, r j * expectation ρ (D j) := by
  simp [expectation, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    Complex.re_sum, Complex.mul_re]

/-- The payoff with probabilities scaled by the same factor as the
reference is that factor times the normalized functional. -/
theorem payoff_eq_scaled_of_expectations {T S : Type*} [Fintype T] [Fintype S]
    (ρ : Matrix T T ℂ) (D : S → Matrix T T ℂ) (α β γ : S → ℝ)
    (s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0) :
    payoff s k (fun j => k * expectation ρ (D j)) α β γ =
      k * functional s ρ (∑ j, (α j : ℂ) • D j)
        (∑ j, (β j : ℂ) • D j) (∑ j, (γ j : ℂ) • D j) := by
  have hsum (r : S → ℝ) :
      (∑ j, r j * (k * expectation ρ (D j))) = k * ∑ j, r j * expectation ρ (D j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [payoff, functional, hsum, expectation_weighted_sum]
  field_simp

/-- With an effective operator from the product-effect model of Eq. (4)
and the three trusted-input decompositions, Eq. (3) equals `k` times
Eq. (2) evaluated on the normalized effective operator in Eq. (5). -/
theorem payoff_eq_scaled_functional {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : I → ℝ) (L : I → Matrix ι ι ℂ) (R : I → Matrix κ κ ℂ)
    (D : S → Matrix (ι × κ) (ι × κ) ℂ) (α β γ : S → ℝ)
    (s k : ℝ) (hs : s ≠ 0) (hk : k ≠ 0) :
    let B := effective p L R
    let ρ := (k : ℂ)⁻¹ • B
    payoff s k (fun j => expectation B (D j)) α β γ =
      k * functional s ρ (∑ j, (α j : ℂ) • D j)
        (∑ j, (β j : ℂ) • D j) (∑ j, (γ j : ℂ) • D j) := by
  dsimp only
  have hProb (j : S) :
      k * expectation ((k : ℂ)⁻¹ • effective p L R) (D j) =
        expectation (effective p L R) (D j) := by
    rw [← Complex.ofReal_inv, expectation_smul, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  simp_rw [← hProb]
  exact payoff_eq_scaled_of_expectations _ D α β γ s k hs hk

/-- The joint probability in the effective-effect formula of Eq. (4),
evaluated on the two transposed trusted input states. -/
theorem effective_product_expectation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : I → ℝ) (L : I → Matrix ι ι ℂ) (R : I → Matrix κ κ ℂ)
    (τ : Matrix ι ι ℂ) (ω : Matrix κ κ ℂ) :
    expectation (effective p L R) (τ.transpose ⊗ₖ ω.transpose) =
      ∑ i, p i * ((L i * τ.transpose).trace * (R i * ω.transpose).trace).re := by
  unfold expectation effective
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re (↑(p i)), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end QatlibQuantumEntanglement.Papers.MdiNonlin21
