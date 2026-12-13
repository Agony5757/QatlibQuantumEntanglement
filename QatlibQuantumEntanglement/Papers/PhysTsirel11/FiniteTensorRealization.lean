module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Finite tensor embeddings and assemblage effects

Definitions 1–3 and the inverse-square-root construction in Lemma 4
of arXiv:1105.3373v1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhysTsirel11

open Matrix
open scoped Kronecker ComplexOrder

variable {A B O : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype O]

/-- Alice's local effect acting in the tensor-product space. -/
def left (P : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ :=
  P ⊗ₖ (1 : Matrix B B ℂ)

/-- Bob's local effect acting in the tensor-product space. -/
def right (Q : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ Q

/-- A tensor representation embeds into a commuting operator model
with the same joint effect. -/
theorem tensor_effect_products (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    left (B := B) P * right (A := A) Q = P ⊗ₖ Q ∧
      right (A := A) Q * left (B := B) P = P ⊗ₖ Q := by
  simp only [left, right, ← mul_kronecker_mul, mul_one, one_mul, and_self]

/-- Positivity, the identity sum and the projection equation are
preserved by the embedding of Alice's measurement. -/
theorem tensor_left_measurement (P : O → Matrix A A ℂ)
    (hsum : ∑ a, P a = 1) (hpos : ∀ a, (P a).PosSemidef)
    (hproj : ∀ a, P a * P a = P a) :
    (∑ a, left (B := B) (P a)) = 1 ∧
      (∀ a, (left (B := B) (P a)).PosSemidef) ∧
      ∀ a, left (B := B) (P a) * left (B := B) (P a) = left (B := B) (P a) := by
  refine ⟨?_, fun a => (hpos a).kronecker Matrix.PosSemidef.one, ?_⟩
  · have h : (∑ a, left (B := B) (P a)) = left (B := B) (∑ a, P a) := by
      ext x y
      simp only [left, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h, hsum, left, one_kronecker_one]
  · intro a
    simp only [left, ← mul_kronecker_mul, hproj, mul_one]

/-- The inverse-square-root effect from Eq. (4). -/
def assemblageEffect (R σ : Matrix A A ℂ) : Matrix A A ℂ := (R * σ * R).transpose

/-- Hermitian inverse transport sends a positive assemblage to positive
effects. Its total must be one if the sum of the source assemblage is
the square of the invertible positive root. -/
theorem assemblageEffect_povm (S R : Matrix A A ℂ) (σ : O → Matrix A A ℂ)
    (hR : R.IsHermitian) (hinv₁ : R * S = 1) (hinv₂ : S * R = 1)
    (ht : ∑ a, σ a = S * S) (hσ : ∀ a, (σ a).PosSemidef) :
    (∀ a, (assemblageEffect R (σ a)).PosSemidef) ∧
      (∑ a, assemblageEffect R (σ a)) = 1 := by
  constructor
  · intro a
    unfold assemblageEffect
    have h := (hσ a).conjTranspose_mul_mul_same R
    rw [hR.eq] at h
    exact h.transpose
  · have h : (∑ a, assemblageEffect R (σ a)) = (R * (∑ a, σ a) * R).transpose := by
      simp only [assemblageEffect, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_sum]
    rw [h, ht, ← Matrix.mul_assoc R S S, hinv₁, one_mul, hinv₂, Matrix.transpose_one]

/-- Transporting a positive source effect back through the same root
recovers the original assemblage contribution. -/
theorem recover_assemblage (S R σ : Matrix A A ℂ)
    (hinv₁ : R * S = 1) (hinv₂ : S * R = 1) :
    S * (assemblageEffect R σ).transpose * S = σ := by
  rw [assemblageEffect, transpose_transpose, ← Matrix.mul_assoc S (R * σ) R,
    ← Matrix.mul_assoc S R σ, hinv₂, one_mul, Matrix.mul_assoc σ R S, hinv₁, mul_one]

end QatlibQuantumEntanglement.Papers.PhysTsirel11
