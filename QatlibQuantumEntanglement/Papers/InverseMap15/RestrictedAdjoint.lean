module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
# Entanglement witnesses from restricted adjoint maps

Mozrzymas, Rutkowski and Studziński, arXiv:1503.00528v4,
Theorem 1 and Eqs. (3)–(11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.InverseMap15

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped Kronecker ComplexOrder

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

omit [DecidableEq I] in
/-- The trace adjoint extends to a product tester on an untouched
reference subsystem. -/
theorem trace_refMap_product_adjoint
    (Φ Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hAdj : ∀ X Y, (Φ X * Y).trace = (X * Ψ Y).trace)
    (W : Matrix (A × I) (A × I) ℂ) (P : Matrix A A ℂ) (Q : Matrix I I ℂ) :
    (refMap A Φ W * (P ⊗ₖ Q)).trace = (W * (P ⊗ₖ Ψ Q)).trace := by
  rw [sum_single_kronecker_block W]
  simp only [map_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [refMap_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.trace_kronecker, hAdj]

omit [DecidableEq I] in
/-- Theorem 1. Surjectivity onto normalized rank-one projectors from the
chosen positive projection domain yields block positivity of the original witness. -/
theorem product_nonneg_of_positive_refMap
    (Φ Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hAdj : ∀ X Y, (Φ X * Y).trace = (X * Ψ Y).trace)
    (W : Matrix (A × I) (A × I) ℂ) (hW : (refMap A Φ W).PosSemidef)
    (k : ℕ) (hsurj : ∀ b : I → ℂ, star b ⬝ᵥ b = 1 →
      ∃ Q : Matrix I I ℂ, Q.IsHermitian ∧ Q * Q = Q ∧ Q.trace = k ∧ Ψ Q = pureState b)
    (a : A → ℂ) (b : I → ℂ) (hb : star b ⬝ᵥ b = 1) :
    0 ≤ (W * pureState (prodVec a b)).trace := by
  obtain ⟨Q, hQh, hQ2, _, hQ⟩ := hsurj b hb
  have hQpos : Q.PosSemidef := by
    simpa only [hQh.eq, hQ2] using Matrix.posSemidef_conjTranspose_mul_self Q
  rw [pureState_prodVec, ← hQ, ← trace_refMap_product_adjoint Φ Ψ hAdj]
  exact trace_mul_posSemidef_nonneg hW ((Matrix.posSemidef_vecMulVec_self_star a).kronecker hQpos)

variable (I)

/-- The standard finite-dimensional reduction of Eq. (9). -/
def reduction : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  (Matrix.traceLinearMap (n := I) ℂ ℂ).smulRight 1 - LinearMap.id

/-- The inverse reduction map in Eq. (7). -/
noncomputable def inverseReduction : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ((Fintype.card I : ℂ) - 1)⁻¹ • (Matrix.traceLinearMap (n := I) ℂ ℂ).smulRight 1 -
    LinearMap.id

variable {I}

private theorem reduction_apply (X : Matrix I I ℂ) :
    reduction I X = X.trace • 1 - X := rfl

private theorem inverseReduction_apply (X : Matrix I I ℂ) :
    inverseReduction I X = (((Fintype.card I : ℂ) - 1)⁻¹ * X.trace) • 1 - X := by
  simp [inverseReduction, smul_smul]

/-- Eq. (9). The map in Eq. (7) is the inverse of the reduction map
for every finite dimension greater than one. -/
theorem inverseReduction_reduction (hd : 2 ≤ Fintype.card I) (X : Matrix I I ℂ) :
    inverseReduction I (reduction I X) = X := by
  have hd' : (1 : ℂ) ≠ Fintype.card I := by exact_mod_cast (show 1 ≠ Fintype.card I by omega)
  have hn : (Fintype.card I : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hd'.symm
  rw [inverseReduction_apply, reduction_apply, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  have hcoef : ((Fintype.card I : ℂ) - 1)⁻¹ *
      (X.trace * (Fintype.card I : ℂ) - X.trace) = X.trace := by
    field_simp [hn]
  rw [hcoef]
  abel

/-- Proposition 1. Inverse reduction sends a rank-`d-1` orthogonal
projection to its rank-one complement. -/
theorem inverseReduction_projector (hd : 2 ≤ Fintype.card I) (P : Matrix I I ℂ)
    (htr : P.trace = (Fintype.card I : ℂ) - 1) :
    inverseReduction I P = 1 - P := by
  have hd' : (1 : ℂ) ≠ Fintype.card I := by exact_mod_cast (show 1 ≠ Fintype.card I by omega)
  rw [inverseReduction_apply, htr, inv_mul_cancel₀ (sub_ne_zero.mpr hd'.symm), one_smul]

/-- Each trace-one orthogonal projector has an orthogonal projector of
trace `d-1` as a preimage under inverse reduction. -/
theorem inverseReduction_rankOne_surjective (hd : 2 ≤ Fintype.card I)
    (Q : Matrix I I ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (htr : Q.trace = 1) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧
      P.trace = (Fintype.card I : ℂ) - 1 ∧ inverseReduction I P = Q := by
  have hptr : (1 - Q).trace = (Fintype.card I : ℂ) - 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
  refine ⟨1 - Q, Matrix.isHermitian_one.sub hQ, ?_, hptr, ?_⟩
  · calc
      _ = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = _ := by rw [hQ2]; abel
  · rw [inverseReduction_projector hd _ hptr]
    abel

end QatlibQuantumEntanglement.Papers.InverseMap15
