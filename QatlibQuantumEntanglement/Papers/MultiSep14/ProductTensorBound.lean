module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation pairings of finite product coefficient arrays

Li, Wang, Fei and Li-Jost, arXiv:1402.4428v1, Eqs. (3)–(7), (16)–(17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiSep14

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The Euclidean coefficient length used for a local Bloch coefficient array. -/
noncomputable def length (x : I → ℝ) : ℝ := ‖(EuclideanSpace.equiv I ℝ).symm x‖

private theorem length_nonneg (x : I → ℝ) : 0 ≤ length x := norm_nonneg _

/-- The spectral norm bounds the bilinear correlation for a rank-one
coefficient array, as in the source's product-state step. -/
theorem abs_pairing_rankOne_le [DecidableEq I] [DecidableEq J] (M : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * (length x * length y) := by
  let u := (EuclideanSpace.equiv I ℝ).symm x
  let v := (EuclideanSpace.equiv J ℝ).symm y
  let z := (EuclideanSpace.equiv I ℝ).symm (M *ᵥ y)
  have hvec : ‖z‖ ≤ ‖M‖ * ‖v‖ := M.l2_opNorm_mulVec v
  have hinner : inner ℝ u z = x ⬝ᵥ (M *ᵥ y) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, u, z, dotProduct_comm]
  rw [← hinner]
  calc
    |inner ℝ u z| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
    _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
    _ = ‖M‖ * (length x * length y) := by
      change ‖u‖ * (‖M‖ * ‖v‖) = ‖M‖ * (‖u‖ * ‖v‖)
      ring

/-- Coefficient pairing with a rectangular real test matrix. -/
def pairing (M T : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, M i j * T i j

private theorem pairing_rankOne (M : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    pairing M (vecMulVec x y) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [pairing, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The source's operator-norm correlation bound for an arbitrary finite
convex mixture of products with the supplied local coefficient radii. -/
theorem abs_pairing_mixture_le [DecidableEq I] [DecidableEq J] (M : Matrix I J ℝ) (p : K → ℝ)
    (x : K → I → ℝ) (y : K → J → ℝ) (hx hy : ℝ)
    (hp : ∀ k, 0 ≤ p k) (ht : ∑ k, p k = 1)
    (hX : ∀ k, length (x k) ≤ hx) (hY : ∀ k, length (y k) ≤ hy) (hhx : 0 ≤ hx) :
    |pairing M (∑ k, p k • vecMulVec (x k) (y k))| ≤ ‖M‖ * (hx * hy) := by
  have hsum : pairing M (∑ k, p k • vecMulVec (x k) (y k)) =
      ∑ k, p k * pairing M (vecMulVec (x k) (y k)) := by
    simp only [pairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    let Q (k : K) (i : I) (j : J) := M i j * (p k * vecMulVec (x k) (y k) i j)
    calc
      (∑ i, ∑ j, ∑ k, Q k i j) = ∑ i, ∑ k, ∑ j, Q k i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, Q k i j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [Q]
        ring
  rw [hsum]
  calc
    _ ≤ ∑ k, |p k * pairing M (vecMulVec (x k) (y k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * (‖M‖ * (hx * hy)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (hp k), pairing_rankOne]
      exact mul_le_mul_of_nonneg_left
        ((abs_pairing_rankOne_le M (x k) (y k)).trans <| mul_le_mul_of_nonneg_left
          (mul_le_mul (hX k) (hY k) (length_nonneg _) hhx) (norm_nonneg M)) (hp k)
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- The square of a product tensor's coefficient length factors over the
local sites. This computation is independent of which site is unfolded. -/
theorem sum_tensor_sq {S : Type*} [Fintype S] [DecidableEq S]
    {L : S → Type*} [∀ s, Fintype (L s)] (v : ∀ s, L s → ℝ) :
    (∑ i : (∀ s, L s), (∏ s, v s (i s)) ^ 2) =
      ∏ s, ∑ i, v s i ^ 2 := by
  rw [Fintype.prod_sum]
  simp only [Finset.prod_pow]

end QatlibQuantumEntanglement.Papers.MultiSep14
