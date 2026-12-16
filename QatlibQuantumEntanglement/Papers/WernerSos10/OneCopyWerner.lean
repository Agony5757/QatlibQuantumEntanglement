module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The single-copy Schmidt-rank-two bound for Werner operators

Hiroshima, arXiv:1007.1830v1, the Werner example preceding §II
and its one-copy Schmidt-rank-two expectation.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WernerSos10

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair

variable {I : Type*} [Fintype I]

/-- The unnormalized maximally entangled vector in the selected basis. -/
def omega [DecidableEq I] (ij : I × I) : ℂ := if ij.1 = ij.2 then 1 else 0

/-- The numerator Λ(α) of the partially transposed Werner state. -/
noncomputable def partialWerner [DecidableEq I] (α : ℝ) : Matrix (I × I) (I × I) ℂ :=
  1 - (α : ℂ) • pureState (omega (I := I))

omit [Fintype I] in
/-- Partial transposition converts the flip into the actual
unnormalized maximally entangled projector appearing in the source. -/
theorem partialTranspose_wernerNumerator [DecidableEq I] (α : ℝ) :
    partialTransposeRef (1 - (α : ℂ) • flip (I := I)) = partialWerner α := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialWerner, partialTransposeRef_apply, Matrix.one_apply, QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, omega,
    pureState, Matrix.vecMulVec_apply, Prod.mk.injEq, ← ite_and, eq_comm (a := i), and_comm]

/-- Overlap against the unnormalized maximally entangled vector. -/
def diagonalOverlap (v : I × I → ℂ) : ℂ := ∑ i, v (i, i)

private theorem omega_dotProduct [DecidableEq I] (v : I × I → ℂ) :
    star (omega (I := I)) ⬝ᵥ v = diagonalOverlap v := by
  simp [dotProduct, diagonalOverlap, omega, Fintype.sum_prod_type, ite_mul]

private theorem productOverlap_norm_le_one (x y : I → ℂ)
    (hx : (∑ i, ‖x i‖ ^ 2) ≤ 1) (hy : (∑ i, ‖y i‖ ^ 2) ≤ 1) :
    ‖diagonalOverlap (prodVec x y)‖ ≤ 1 := by
  have hsx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsy : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖x i‖) (fun i => ‖y i‖)
  have hprod : (∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) ≤ 1 := by
    simpa using mul_le_mul hx hy hsy (show (0 : ℝ) ≤ 1 by norm_num)
  have hnorm : (∑ i, ‖x i‖ * ‖y i‖) ≤ 1 := by
    have hsn : 0 ≤ ∑ i, ‖x i‖ * ‖y i‖ := Finset.sum_nonneg fun _ _ => by positivity
    exact (sq_le_sq₀ hsn (by norm_num)).mp ((hsum.trans hprod).trans (by norm_num))
  have htriangle : ‖diagonalOverlap (prodVec x y)‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    simpa [diagonalOverlap, prodVec, norm_mul] using
      (norm_sum_le Finset.univ (fun i => x i * y i))
  exact htriangle.trans hnorm

/-- A vector presented in the two-term Schmidt form used in the source. -/
def twoTerm (a b : ℝ) (x u y v : I → ℂ) : I × I → ℂ :=
  (a : ℂ) • prodVec x y + (b : ℂ) • prodVec u v

/-- The squared maximally entangled overlap is at most two on normalized
two-term Schmidt data. Nonnegativity of the coefficients and the local
norm bounds suffice for the overlap calculation. -/
theorem twoTerm_overlap_sq_le_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (x u y v : I → ℂ) (hx : (∑ i, ‖x i‖ ^ 2) ≤ 1) (hu : (∑ i, ‖u i‖ ^ 2) ≤ 1)
    (hy : (∑ i, ‖y i‖ ^ 2) ≤ 1) (hv : (∑ i, ‖v i‖ ^ 2) ≤ 1) :
    ‖diagonalOverlap (twoTerm a b x u y v)‖ ^ 2 ≤ 2 := by
  have hsum : diagonalOverlap (twoTerm a b x u y v) =
      (a : ℂ) * diagonalOverlap (prodVec x y) + (b : ℂ) * diagonalOverlap (prodVec u v) := by
    simp [diagonalOverlap, twoTerm, Finset.sum_add_distrib, Finset.mul_sum]
  have hmono : ‖diagonalOverlap (twoTerm a b x u y v)‖ ≤ a + b := by
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    have h₁ := mul_le_mul_of_nonneg_left (productOverlap_norm_le_one x y hx hy) ha
    have h₂ := mul_le_mul_of_nonneg_left (productOverlap_norm_le_one u v hu hv) hb
    linarith
  exact ((sq_le_sq₀ (norm_nonneg _) (add_nonneg ha hb)).mpr hmono).trans (by
    nlinarith [sq_nonneg (a - b)])

/-- The concrete overlap formula on normalized inputs. -/
theorem partialWerner_expectation [DecidableEq I] (α : ℝ) (v : I × I → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    (star v ⬝ᵥ (partialWerner α *ᵥ v)).re = 1 - α * ‖diagonalOverlap v‖ ^ 2 := by
  have hs : pureState (omega (I := I)) *ᵥ v =
      (star (omega (I := I)) ⬝ᵥ v) • omega := by
    simpa only [pureState, op_smul_eq_smul] using
      Matrix.vecMulVec_mulVec (omega (I := I)) (star (omega (I := I))) v
  have hpair : star v ⬝ᵥ omega (I := I) = star (diagonalOverlap v) := by
    rw [← omega_dotProduct, star_dotProduct]
  rw [partialWerner, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hs,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, hv, hpair, omega_dotProduct, smul_eq_mul,
    smul_eq_mul, RCLike.star_def, Complex.mul_conj', Complex.sub_re, Complex.one_re,
    Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- For 0 ≤ α ≤ 1/2 the one-copy quadratic form is nonnegative on
every normalized vector represented by the given two-term Schmidt data. -/
theorem oneCopy_nonnegative [DecidableEq I] {α a b : ℝ} (hα : 0 ≤ α) (hhalf : α ≤ 1 / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (x u y v : I → ℂ) (hx : (∑ i, ‖x i‖ ^ 2) ≤ 1) (hu : (∑ i, ‖u i‖ ^ 2) ≤ 1)
    (hy : (∑ i, ‖y i‖ ^ 2) ≤ 1) (hv : (∑ i, ‖v i‖ ^ 2) ≤ 1)
    (hnorm : star (twoTerm a b x u y v) ⬝ᵥ twoTerm a b x u y v = 1) :
    0 ≤ (star (twoTerm a b x u y v) ⬝ᵥ (partialWerner α *ᵥ twoTerm a b x u y v)).re := by
  rw [partialWerner_expectation _ _ hnorm]
  have hprod := mul_le_mul_of_nonneg_left (twoTerm_overlap_sq_le_two ha hb hab x u y v hx hu hy hv) hα
  linarith

/-- The maximally entangled vector certifies a negative partial transpose
when the source parameter exceeds 1/d. -/
theorem partialWerner_not_posSemidef_of_one_lt [DecidableEq I] [Nonempty I] {α : ℝ}
    (hα : 1 < α * (Fintype.card I : ℝ)) :
    ¬ (partialWerner (I := I) α).PosSemidef := by
  intro hpsd
  let w : I × I → ℂ := omega (I := I)
  have hw : star w ⬝ᵥ w = (Fintype.card I : ℂ) := by
    rw [omega_dotProduct]
    simp [w, diagonalOverlap, omega]
  have hv : pureState w *ᵥ w = (star w ⬝ᵥ w) • w := by
    simpa only [pureState, op_smul_eq_smul] using Matrix.vecMulVec_mulVec w (star w) w
  have hq := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w)).1
  change 0 ≤ (star w ⬝ᵥ ((1 - (α : ℂ) • pureState w) *ᵥ w)).re at hq
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at hq
  have hneg := mul_neg_of_pos_of_neg (show 0 < (Fintype.card I : ℝ) by exact_mod_cast Fintype.card_pos)
    (show 1 - α * (Fintype.card I : ℝ) < 0 by linarith)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hq
  linarith [hq, hneg]

end QatlibQuantumEntanglement.Papers.WernerSos10
