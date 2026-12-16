module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The nonlinear witness from qubit block expectations

Shen, Liang, Li, Yu and Fei, arXiv:2001.05269v1,
Proposition 2, Corollary 1 and Proposition 3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QubitNonlin20

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped Kronecker ComplexOrder

variable {I : Type*} [Fintype I]

/-- Each entry traces the corresponding block of the witness paired
against the indicated bipartite state. -/
def blockMoments (W ρ : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((Matrix.single i j 1 ⊗ₖ block W i j) * ρ).trace

/-- The qubit matrix obtained by pairing each block with a qudit vector. -/
def compression (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (b : I → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => (block W i j * pureState b).trace

private theorem compression_isHermitian (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ)
    (hW : W.IsHermitian) (b : I → ℂ) : (compression W b).IsHermitian := by
  have hb : (pureState b).IsHermitian := (Matrix.posSemidef_vecMulVec_self_star b).isHermitian
  ext i j
  have hB : (block W j i)ᴴ = block W i j := by
    ext x y
    exact congrFun (congrFun hW.eq (i, x)) (j, y)
  rw [Matrix.conjTranspose_apply]
  change star ((block W j i * pureState b).trace) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hb.eq, hB, Matrix.trace_mul_comm]
  rfl

/-- The block moments on a product state are a diagonal congruence of
the corresponding qudit compression. -/
theorem blockMoments_product (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ)
    (a : Fin 2 → ℂ) (b : I → ℂ) :
    blockMoments W (pureState (prodVec a b)) = (diagonal a)ᴴ * compression W b * diagonal a := by
  ext i j
  unfold blockMoments
  rw [pureState_prodVec, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_single_mul]
  simp only [one_smul, pureState, Matrix.vecMulVec_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, compression, Pi.star_apply]
  ring

/-- Summing the measured block moments gives the linear witness score. -/
theorem trace_eq_sum_blockMoments (W ρ : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) :
    (W * ρ).trace = ∑ i, ∑ j, blockMoments W ρ i j := by
  conv_lhs => rw [sum_single_kronecker_block W]
  simp only [Matrix.sum_mul, Matrix.trace_sum, blockMoments]

private theorem productTrace_eq_compression (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ)
    (a : Fin 2 → ℂ) (b : I → ℂ) :
    (W * pureState (prodVec a b)).trace = star a ⬝ᵥ (compression W b *ᵥ a) := by
  rw [trace_eq_sum_blockMoments, blockMoments_product]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A block-positive witness has positive two-by-two block moments
on every finite positive mixture of pure product states. -/
theorem blockMoments_posSemidef {S : Type*} [Fintype S]
    (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (hW : W.IsHermitian)
    (hpos : ∀ a : Fin 2 → ℂ, ∀ b : I → ℂ, 0 ≤ (W * pureState (prodVec a b)).trace)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (a : S → Fin 2 → ℂ) (b : S → I → ℂ) :
    (blockMoments W (∑ s, (p s : ℂ) • pureState (prodVec (a s) (b s)))).PosSemidef := by
  have hsum : blockMoments W (∑ s, (p s : ℂ) • pureState (prodVec (a s) (b s))) =
      ∑ s, (p s : ℂ) • blockMoments W (pureState (prodVec (a s) (b s))) := by
    ext i j
    simp [blockMoments, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rw [hsum]
  apply Matrix.posSemidef_sum
  intro s _
  have hC : (compression W (b s)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨compression_isHermitian W hW _, fun x => ?_⟩
    rw [← productTrace_eq_compression]
    exact hpos x (b s)
  rw [blockMoments_product]
  exact (hC.conjTranspose_mul_mul_same (diagonal (a s))).smul (Complex.zero_le_real.mpr (hp s))

/-- The real off-diagonal expectation obeys the nonlinear criterion of
Corollary 1 whenever its two-by-two block moment is positive. -/
theorem nonlinear_nonneg_of_blockMoment {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : M.PosSemidef) :
    0 ≤ (M 0 0).re * (M 1 1).re - (M 0 1).re ^ 2 := by
  have hdiag (i : Fin 2) : (↑(M i i).re : ℂ) = M i i := by
    have hh := congrArg Complex.im (congrFun (congrFun h.isHermitian.eq i) i)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      linarith
  have h10 : star (M 0 1) = M 1 0 := congrFun (congrFun h.isHermitian.eq 1) 0
  have he : pairBlock (M 0 0).re (M 1 1).re (M 0 1) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairBlock, hdiag, h10]
  rw [← he] at h
  have hn := ((pairBlock_posSemidef_iff _ _ _).mp h).2.2
  rw [Complex.normSq_apply] at hn
  nlinarith [sq_nonneg (M 0 1).im]

/-- Corollary 1 on the finite pure-product mixtures, with the
off-diagonal moment equal to half the Hermitian off-diagonal score. -/
theorem nonlinear_nonneg_on_mixture {S : Type*} [Fintype S]
    (W : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) (hW : W.IsHermitian)
    (hpos : ∀ a : Fin 2 → ℂ, ∀ b : I → ℂ, 0 ≤ (W * pureState (prodVec a b)).trace)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (a : S → Fin 2 → ℂ) (b : S → I → ℂ) :
    let M := blockMoments W (∑ s, (p s : ℂ) • pureState (prodVec (a s) (b s)))
    0 ≤ (M 0 0).re * (M 1 1).re - (M 0 1).re ^ 2 :=
  nonlinear_nonneg_of_blockMoment (blockMoments_posSemidef W hW hpos p hp a b)

/-- With nonnegative diagonal expectations, every negative linear
witness score forces violation of the nonlinear inequality. -/
theorem nonlinear_detects_of_linear_negative {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y + 2 * z < 0) :
    x * y - z ^ 2 < 0 := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  have hlt : x + y < -2 * z := by linarith
  have hs := (sq_lt_sq₀ hxy (show 0 ≤ -2 * z by linarith)).mpr hlt
  nlinarith [sq_nonneg (x-y)]

end QatlibQuantumEntanglement.Papers.QubitNonlin20
