module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
public import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing

/-!
# Uniform quantum-input noise and its trace adjoint

Sen, Srivastava, Mal, Sen De and Sen, arXiv:2012.09089v1,
§III, Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiInputNoise20

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability
open scoped Kronecker ComplexOrder

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype A] [Fintype B] in
/-- The trace adjoint of uniform input noise preserves the separable cone
provided it sends each positive product effect into that cone. -/
theorem adjoint_separable_of_product_positive
    (Ψ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (hΨ : ∀ P : Matrix A A ℂ, ∀ Q : Matrix B B ℂ,
      P.PosSemidef → Q.PosSemidef → IsSeparable (Ψ (P ⊗ₖ Q)))
    {E : Matrix (A × B) (A × B) ℂ} (hE : IsSeparable E) :
    IsSeparable (Ψ E) :=
  MdiMeasurement.adjoint_separable_of_product_positive Ψ hΨ hE

/-- Theorem 1 for a finite input decomposition and a separable effective
measurement effect. Uniformity permits the same adjoint for all inputs. -/
theorem noisy_score_nonnegative
    (Λ Ψ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (hAdj : ∀ E X, (E * Λ X).trace = (Ψ E * X).trace)
    (hΨ : ∀ P : Matrix A A ℂ, ∀ Q : Matrix B B ℂ,
      P.PosSemidef → Q.PosSemidef → IsSeparable (Ψ (P ⊗ₖ Q)))
    (β : I → ℝ) (τ : I → Matrix A A ℂ) (ω : I → Matrix B B ℂ)
    {W E : Matrix (A × B) (A × B) ℂ}
    (hW : W = ∑ i, (β i : ℂ) • (τ i ⊗ₖ ω i))
    (hpos : ∀ S, IsSeparable S → 0 ≤ (W * S).trace.re)
    (hE : IsSeparable E) :
    0 ≤ (∑ i, β i * (E * Λ (τ i ⊗ₖ ω i)).trace.re) := by
  have heq : (∑ i, β i * (E * Λ (τ i ⊗ₖ ω i)).trace.re) = (W * Ψ E).trace.re := by
    rw [hW, Matrix.trace_mul_comm, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hAdj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [heq]
  exact hpos _ (adjoint_separable_of_product_positive Ψ hΨ hE)

end QatlibQuantumEntanglement.Papers.MdiInputNoise20
