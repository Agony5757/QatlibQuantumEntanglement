module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.WitnessSign
public import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
public import QatlibQuantumEntanglement.Concepts.Separability.SeparableNormalization

/-!
# Uniform quantum-input noise for the nonlinear MDI witness

Sen, Srivastava and Sen, arXiv:2203.07192v1,
§IV.A, Eq. (11), Theorem 1 and Corollary 1.1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiClose22

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open QatlibQuantumEntanglement.Papers.MdiNonlin21
open QatlibQuantumEntanglement.Concepts.Separability.SeparableNormalization
open scoped Kronecker ComplexOrder

variable {D E : ℕ}

local notation "InputOp" => Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ

/-- If the common noisy reference has probability zero, every noisy input
gives zero probability for this effective outcome. -/
theorem noisyProbability_eq_zero_of_reference_zero
    (Λ Ψ : InputOp →ₗ[ℂ] InputOp)
    (hAdj : ∀ G X, (G * Λ X).trace = (Ψ G * X).trace)
    {G : InputOp} (hG : IsSeparable (Ψ G))
    (hzero : expectation G (Λ 1) = 0) (X : InputOp) :
    expectation G (Λ X) = 0 := by
  have htr : (Ψ G).trace = 0 := by
    unfold expectation at hzero
    rw [hAdj, mul_one] at hzero
    rw [← trace_eq_real_of_psd hG.posSemidef, hzero, Complex.ofReal_zero]
  have hG0 := hG.posSemidef.trace_eq_zero_iff.mp htr
  unfold expectation
  rw [hAdj, hG0, zero_mul]
  simp

/-- Theorem 1 at a positive reference trace. The same noisy input map is
used for the three trusted decompositions and the maximally mixed reference. -/
theorem uniformNonlinearPayoff_nonneg {S : Type*} [Fintype S] [NeZero D] [NeZero E]
    (Λ Ψ : InputOp →ₗ[ℂ] InputOp)
    (hAdj : ∀ G X, (G * Λ X).trace = (Ψ G * X).trace)
    (hΨ : ∀ G, IsSeparable G → IsSeparable (Ψ G))
    {G : InputOp} (hG : IsSeparable G)
    (τ : S → Operator D) (ν : S → Operator E) (α β γ : S → ℝ)
    (φ ψ : QState (Fin D × Fin E))
    (s : ℝ) (hs : 0 < s) (hk : 0 < expectation G (Λ 1))
    (hW : (∑ j, (α j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)) = parentWitness φ)
    (hH : (∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)).IsHermitian)
    (hA : (∑ j, (γ j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)).IsHermitian)
    (hX : witnessSignal φ ψ =
      (∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)) +
        Complex.I • (∑ j, (γ j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)))
    (hψ : ∀ (a : QState (Fin D)) (b : QState (Fin E)),
      Normalized a → Normalized b → Complex.normSq (star ψ ⬝ᵥ TensorState a b) ≤ s) :
    0 ≤ payoff s (expectation G (Λ 1))
      (fun j => expectation G (Λ ((τ j).transpose ⊗ₖ (ν j).transpose))) α β γ := by
  let Z (j : S) := (τ j).transpose ⊗ₖ (ν j).transpose
  let k := expectation G (Λ 1)
  let ρ := (k : ℂ)⁻¹ • Ψ G
  have hsep := hΨ G hG
  have htrace : (Ψ G).trace = (k : ℂ) := by
    dsimp [k, expectation]
    rw [hAdj, mul_one, trace_eq_real_of_psd hsep.posSemidef]
  have hkC : (k : ℂ) ≠ 0 := by
    exact_mod_cast hk.ne'
  have hrescale : (k : ℂ) • ρ = Ψ G := by
    change (k : ℂ) • ((k : ℂ)⁻¹ • Ψ G) = Ψ G
    rw [smul_smul, mul_inv_cancel₀ hkC, one_smul]
  have hprob (j : S) : expectation G (Λ (Z j)) = k * expectation ρ (Z j) := by
    unfold expectation
    rw [hAdj, ← hrescale, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  obtain ⟨hρ, ht⟩ := condition_separable hsep hk htrace
  change 0 ≤ payoff s k (fun j => expectation G (Λ (Z j))) α β γ
  simp_rw [hprob]
  rw [payoff_eq_scaled_of_expectations ρ Z α β γ s k hs.ne' hk.ne', hW]
  exact mul_nonneg hk.le
    (functional_nonneg_of_separable _ _ _ φ ψ s hs
      (separableState_of_trace_one hρ ht) hH hA hX hψ)

/-- Corollary 1.1. A tensor product of adjoints that preserve positivity
on their own subsystem preserves the cone of separable effects. -/
theorem localNoiseAdjoint_separable
    (Ψ : InputOp →ₗ[ℂ] InputOp)
    (L : Operator D →ₗ[ℂ] Operator D) (R : Operator E →ₗ[ℂ] Operator E)
    (hTensor : ∀ P Q, Ψ (P ⊗ₖ Q) = L P ⊗ₖ R Q)
    (hL : ∀ P, P.PosSemidef → (L P).PosSemidef)
    (hR : ∀ Q, Q.PosSemidef → (R Q).PosSemidef)
    {G : InputOp} (hG : IsSeparable G) :
    IsSeparable (Ψ G) := by
  apply Concepts.Separability.MdiMeasurement.adjoint_separable_of_product_positive Ψ _ hG
  intro P Q hP hQ
  rw [hTensor]
  exact IsSeparable.kronecker (hL P hP) (hR Q hQ)

end QatlibQuantumEntanglement.Papers.MdiClose22
