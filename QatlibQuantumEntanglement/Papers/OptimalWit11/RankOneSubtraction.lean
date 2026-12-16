module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.Abel

/-!
# Checking optimality by nonzero rank-one subtractions

Qi and Hou, arXiv:1109.2300v1, Theorem 2.2. The Choi-side test
against all nonzero positive subtractions reduces to testing one
nonzero vector projector at a time.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OptimalWit11

open Matrix
open scoped ComplexOrder MatrixOrder

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Nonnegative quadratic form on every product vector. -/
def BlockPositive (W : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ u : A → ℂ, ∀ v : B → ℂ, let z := fun i : A × B => u i.1 * v i.2
    0 ≤ (star z ⬝ᵥ (W *ᵥ z)).re

/-- The unnormalized positive rank-one operator determined by a vector. -/
def vectorProjector {I : Type*} (v : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec v (star v)

private theorem vectorProjector_ne_zero {I : Type*} {v : I → ℂ} (h : v ≠ 0) :
    vectorProjector v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  intro hz
  have hh := congrFun (congrFun hz i) i
  change v i * star (v i) = 0 at hh
  exact (mul_ne_zero hi (by simpa using hi)) hh

private theorem blockPositive_add_posSemidef {W P : Matrix (A × B) (A × B) ℂ}
    (hW : BlockPositive W) (hP : P.PosSemidef) : BlockPositive (W + P) := by
  intro u v
  dsimp only
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (hW u v) (hP.re_dotProduct_nonneg _)

private theorem exists_rankOne_remainder {I : Type*} [Fintype I]
    {P : Matrix I I ℂ} (hP : P.PosSemidef) (hne : P ≠ 0) :
    ∃ v : I → ℂ, v ≠ 0 ∧ (P - vectorProjector v).PosSemidef := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hP.nonneg
  change P = C * Cᴴ at hC
  let col (j : I) := fun i => C i j
  have hsum : P = ∑ j, vectorProjector (col j) := by
    rw [hC]
    ext i j
    simp [col, vectorProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  have hn : ∃ j, col j ≠ 0 := by
    by_contra! h
    apply hne
    rw [hsum]
    simp [h, vectorProjector]
  obtain ⟨j, hj⟩ := hn
  refine ⟨col j, hj, ?_⟩
  have hres : P - vectorProjector (col j) = ∑ i ∈ Finset.univ.erase j, vectorProjector (col i) := by
    rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
  rw [hres]
  exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _

/-- In the finite-dimensional witness model, forbidding all nonzero
positive subtractions is equivalent to forbidding all nonzero
rank-one subtractions. -/
theorem no_positive_subtraction_iff_no_rankOne_subtraction (W : Matrix (A × B) (A × B) ℂ) :
    (∀ P, P.PosSemidef → P ≠ 0 → ¬ BlockPositive (W - P)) ↔
      ∀ v, v ≠ 0 → ¬ BlockPositive (W - vectorProjector v) := by
  constructor
  · intro h v hv
    exact h _ (Matrix.posSemidef_vecMulVec_self_star v) (vectorProjector_ne_zero hv)
  · intro h P hP hne hblock
    obtain ⟨v, hv, hres⟩ := exists_rankOne_remainder hP hne
    have hsum : (W - P) + (P - vectorProjector v) = W - vectorProjector v := by abel
    exact h v hv (hsum ▸ blockPositive_add_posSemidef hblock hres)

/-- The nonzero qualification is necessary in the rank-one test:
a zero vector produces no change in the block-positive operator. -/
theorem zero_subtraction_blockPositive {W : Matrix (A × B) (A × B) ℂ}
    (hW : BlockPositive W) : BlockPositive (W - vectorProjector (0 : A × B → ℂ)) := by
  simpa [vectorProjector] using hW

end QatlibQuantumEntanglement.Papers.OptimalWit11
