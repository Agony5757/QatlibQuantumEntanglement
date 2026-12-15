module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import QatlibQuantumEntanglement.Concepts.Separability.Decomposable
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Vanishing blocks of a block-positive matrix

Song and Chen, arXiv:2508.11308v2, §II.B, Lemma 3(i). Compress
to one factor at a time and polarize on the other factor.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitSpectrum25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

private def rightEmbedding [DecidableEq A] (b : B → ℂ) : Matrix (A × B) A ℂ :=
  fun p i => if p.1 = i then b p.2 else 0

omit [Fintype B] in
private theorem rightEmbedding_mulVec [DecidableEq A] (a : A → ℂ) (b : B → ℂ) :
    rightEmbedding b *ᵥ a = prodVec a b := by
  funext p
  simp [rightEmbedding, Matrix.mulVec, dotProduct, prodVec, mul_comm]

private theorem compression_entry [DecidableEq A]
    (W : Matrix (A × B) (A × B) ℂ) (b : B → ℂ) (i j : A) :
    ((rightEmbedding (A := A) b)ᴴ * W * rightEmbedding (A := A) b) i j =
      star b ⬝ᵥ (block W i j *ᵥ b) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rightEmbedding,
    Fintype.sum_prod_type, apply_ite, star_zero, ite_mul, zero_mul, mul_zero,
    dotProduct, Matrix.mulVec, block_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset B))]
  simp only [Fintype.sum_ite_eq', Pi.star_apply, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem matrix_eq_zero_of_quadratic_eq_zero {M : Matrix B B ℂ}
    (h : ∀ b, star b ⬝ᵥ (M *ᵥ b) = 0) : M = 0 := by
  classical
  apply Matrix.toEuclideanLin.injective
  rw [map_zero, ← inner_map_self_eq_zero]
  intro z
  rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct]
  change star ((M *ᵥ WithLp.ofLp z) ⬝ᵥ star (WithLp.ofLp z)) = 0
  rw [dotProduct_comm]
  rw [h, star_zero]

/-- A vanishing diagonal block forces every block in its row and
column to vanish, for arbitrary finite local dimensions. -/
theorem row_column_blocks_eq_zero {W : Matrix (A × B) (A × B) ℂ}
    (hW : W.IsHermitian)
    (hblock : ∀ a : A → ℂ, ∀ b : B → ℂ,
      0 ≤ (star (prodVec a b) ⬝ᵥ (W *ᵥ prodVec a b)).re)
    {i : A} (hi : block W i i = 0) (j : A) :
    block W i j = 0 ∧ block W j i = 0 := by
  classical
  have hcol : block W j i = 0 := by
    apply matrix_eq_zero_of_quadratic_eq_zero
    intro b
    let E := rightEmbedding (A := A) b
    let H := Eᴴ * W * E
    have hH : H.PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_conjTranspose_mul_mul E hW)
      intro a
      have heq : star a ⬝ᵥ (H *ᵥ a) =
          star (prodVec a b) ⬝ᵥ (W *ᵥ prodVec a b) := by
        rw [← rightEmbedding_mulVec a b]
        simp only [H, E, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
      rw [heq]
      apply Complex.le_def.mpr
      refine ⟨by simpa using hblock a b, ?_⟩
      have hconj := congrArg Complex.im
        (hW.star_dotProduct_mulVec_comm (prodVec a b) (prodVec a b))
      simp only [Complex.star_def, Complex.conj_im, Complex.zero_im] at hconj ⊢
      linarith
    have hii : H i i = 0 := by
      change (Eᴴ * W * E) i i = 0
      rw [compression_entry, hi, Matrix.zero_mulVec, dotProduct_zero]
    have hzero : H *ᵥ Pi.single i 1 = 0 := by
      apply hH.dotProduct_mulVec_zero_iff.mp
      simpa using hii
    have hji : H j i = 0 := by
      simpa using congrFun hzero j
    rw [← compression_entry W b j i]
    exact hji
  refine ⟨?_, hcol⟩
  ext a b
  have hentry := congrFun (congrFun hW.eq (i, a)) (j, b)
  have hzero := congrFun (congrFun hcol b) a
  change W (j, b) (i, a) = 0 at hzero
  change star (W (j, b) (i, a)) = W (i, a) (j, b) at hentry
  simp [block, ← hentry, hzero]


/-- A negative trace pairing on a PPT input excludes the decomposable
class described in §II.B. -/
theorem not_decomposable_of_detecting_ppt
    {W ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef)
    (hΓ : (partialTransposeRef ρ).PosSemidef) (hW : (W * ρ).trace.re < 0) :
    ¬∃ P Q : Matrix (A × B) (A × B) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      W = P + partialTransposeRef Q := by
  rintro ⟨P, Q, hP, hQ, rfl⟩
  have hn := QatlibQuantumEntanglement.Concepts.Separability.Decomposable.trace_nonnegative_of_ppt
    hP hQ hρ hΓ
  exact (not_lt_of_ge (Complex.le_def.mp hn).1) hW

end QatlibQuantumEntanglement.Papers.WitSpectrum25
