module

public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The skew-operator criterion for bipartite pure states

arXiv:1212.0082v1, Eqs. (1a)–(1b). The bra of the conjugated ket
pairs by ordinary transpose. Its pairing against a tensor of skew
matrix units is twice the corresponding coefficient minor.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SkewProd12

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open scoped Kronecker

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Matrix unit with a single nonzero entry at the given row and column. -/
def matrixUnit (i j : I) : Matrix I I ℂ :=
  Matrix.of fun p q => if p = i ∧ q = j then 1 else 0

/-- The elementary antisymmetric local matrix in Eq. (1b). -/
def skewUnit (i j : I) : Matrix I I ℂ :=
  matrixUnit i j - matrixUnit j i

private theorem kronecker_matrixUnit (i i' : I) (j j' : J) :
    matrixUnit i i' ⊗ₖ matrixUnit j j' = matrixUnit (i, j) (i', j') := by
  ext p q
  by_cases h : p.2 = j ∧ q.2 = j' <;>
    simp [Matrix.kroneckerMap_apply, matrixUnit, Prod.ext_iff, and_assoc,
      and_left_comm, h]

variable [Fintype I] [Fintype J]

/-- The conjugate-ket overlap from Eq. (1a), expressed as a bilinear
dot product of the coefficient vector and its image. -/
def skewPairing (ψ : I × J → ℂ) (i i' : I) (j j' : J) : ℂ :=
  ψ ⬝ᵥ ((skewUnit i i' ⊗ₖ skewUnit j j') *ᵥ ψ)

omit [DecidableEq J] [Fintype J] in
private theorem matrixUnit_pairing (ψ : I → ℂ) (i j : I) :
    ψ ⬝ᵥ (matrixUnit i j *ᵥ ψ) = ψ i * ψ j := by
  have h : matrixUnit i j *ᵥ ψ = fun p => if p = i then ψ j else 0 := by
    funext p
    by_cases hp : p = i <;>
      simp [matrixUnit, Matrix.mulVec, dotProduct, hp, ite_mul]
  rw [h]
  simp [dotProduct, mul_ite]

/-- The pairing vanishes exactly when the specified 2 × 2 coefficient
minor vanishes. The identity also holds for repeated indices. -/
theorem skewPairing_eq_twice_minor (ψ : I × J → ℂ) (i i' : I) (j j' : J) :
    skewPairing ψ i i' j j' = 2 * (ψ (i, j) * ψ (i', j') - ψ (i, j') * ψ (i', j)) := by
  have h : skewUnit i i' ⊗ₖ skewUnit j j' =
      matrixUnit (i, j) (i', j') - matrixUnit (i, j') (i', j) -
        matrixUnit (i', j) (i, j') + matrixUnit (i', j') (i, j) := by
    rw [← kronecker_matrixUnit, ← kronecker_matrixUnit, ← kronecker_matrixUnit,
      ← kronecker_matrixUnit]
    ext p q
    simp only [skewUnit, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [skewPairing, h]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, matrixUnit_pairing]
  ring

/-- All the skew pairings vanish exactly for product vectors. Thus a
normalized input is entangled exactly when one such pairing is nonzero. -/
theorem isProductState_iff_skewPairing_eq_zero {D E : ℕ}
    (ψ : QState (Fin D × Fin E)) :
    IsProductState ψ ↔ ∀ i i' j j', skewPairing ψ i i' j j' = 0 := by
  constructor
  · rintro ⟨a, b, rfl⟩ i i' j j'
    rw [skewPairing_eq_twice_minor]
    simp only [tensorState_apply]
    ring
  · intro h
    have hminor (i i' : Fin D) (j j' : Fin E) :
        ψ (i, j) * ψ (i', j') = ψ (i, j') * ψ (i', j) := by
      have hh := h i i' j j'
      rw [skewPairing_eq_twice_minor] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
    by_cases hn : ∃ p, ψ p ≠ 0
    · obtain ⟨⟨i', j'⟩, hp⟩ := hn
      refine ⟨fun i => ψ (i, j'), fun j => ψ (i', j) / ψ (i', j'), ?_⟩
      funext ⟨i, j⟩
      rw [tensorState_apply, ← mul_div_assoc, eq_div_iff hp]
      exact hminor i i' j j'
    · push Not at hn
      refine ⟨0, 0, ?_⟩
      funext ⟨i, j⟩
      rw [tensorState_apply, hn]
      simp

end QatlibQuantumEntanglement.Papers.SkewProd12
