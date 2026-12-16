module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Zero product vectors and structural physical approximation

Augusiak, Bae, Tura and Lewenstein, arXiv:1304.2040v2,
Eqs. (3)–(5), (15)–(18).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpaOptimal13

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Equation (3), expressed in the tensor-product coordinate space. -/
def zeroProductVectors (W : Matrix (A × B) (A × B) ℂ) : Set (A × B → ℂ) :=
  {z | (∃ a b, z = prodVec a b) ∧ (star z ⬝ᵥ (W *ᵥ z)).re = 0}

/-- Any positive operator that can be subtracted without losing
block positivity must annihilate all zero product vectors of the witness. -/
theorem sub_positive_annihilates_zeroProductVectors
    {W P : Matrix (A × B) (A × B) ℂ} {ε : ℝ} (hε : 0 < ε) (hP : P.PosSemidef)
    (hsub : ∀ a b, let z := prodVec a b
      0 ≤ (star z ⬝ᵥ ((W - (ε : ℂ) • P) *ᵥ z)).re)
    {z : A × B → ℂ} (hz : z ∈ zeroProductVectors W) : P *ᵥ z = 0 := by
  obtain ⟨⟨a, b, rfl⟩, hzero⟩ := hz
  let z := prodVec a b
  change (star z ⬝ᵥ (W *ᵥ z)).re = 0 at hzero
  have hp := hP.dotProduct_mulVec_nonneg z
  have htest := hsub a b
  change 0 ≤ (star z ⬝ᵥ ((W - (ε : ℂ) • P) *ᵥ z)).re at htest
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hzero, zero_sub] at htest
  have hnonpos := nonpos_of_mul_nonpos_right (nonpos_of_neg_nonneg htest) hε
  exact hP.dotProduct_mulVec_zero_iff.mp
    (Complex.ext (le_antisymm hnonpos (Complex.nonneg_iff.mp hp).1) (Complex.nonneg_iff.mp hp).2.symm)

/-- The spanning property rules out every nonzero positive subtraction in Eq. (4). -/
theorem positiveSubtraction_eq_zero_of_spanning
    {W P : Matrix (A × B) (A × B) ℂ} {ε : ℝ} (hε : 0 < ε) (hP : P.PosSemidef)
    (hspan : Submodule.span ℂ (zeroProductVectors W) = ⊤)
    (hsub : ∀ a b, let z := prodVec a b
      0 ≤ (star z ⬝ᵥ ((W - (ε : ℂ) • P) *ᵥ z)).re) :
    P = 0 := by
  classical
  have hker : Submodule.span ℂ (zeroProductVectors W) ≤ P.mulVecLin.ker := by
    rw [Submodule.span_le]
    intro z hz
    exact sub_positive_annihilates_zeroProductVectors hε hP hsub hz
  rw [hspan, top_le_iff] at hker
  have hmap := LinearMap.ker_eq_top.mp hker
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_apply', hmap]

section Approximation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The interpolation of the witness with the trace-one identity in Eq. (5). -/
noncomputable def approximation (W : Matrix I I ℂ) (p : ℝ) : Matrix I I ℂ :=
  (p : ℂ) • W + (((1 - p) / (Fintype.card I : ℝ) : ℝ) : ℂ) • 1

/-- For nonnegative witness weight the minimum shifted eigenvalue
determines exactly when the interpolated operator is positive semidefinite. -/
theorem approximation_posSemidef_iff
    {W : Matrix I I ℂ} (hW : W.IsHermitian) (j : I)
    (hmin : ∀ i, hW.eigenvalues j ≤ hW.eigenvalues i)
    {p : ℝ} (hp : 0 ≤ p) :
    (approximation W p).PosSemidef ↔
      0 ≤ p * hW.eigenvalues j + (1 - p) / (Fintype.card I : ℝ) := by
  let U := hW.eigenvectorUnitary
  let c : ℝ := (1 - p) / (Fintype.card I : ℝ)
  let e : I → ℂ := fun i => (hW.eigenvalues i : ℂ)
  let d : I → ℂ := fun i => ((p * hW.eigenvalues i + c : ℝ) : ℂ)
  have hWdiag : W = Unitary.conjStarAlgAut ℂ _ U (diagonal e) := hW.spectral_theorem
  have hdiag : (p : ℂ) • diagonal e + (c : ℂ) • (1 : Matrix I I ℂ) = diagonal d := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [e, d, Complex.ofReal_add, Complex.ofReal_mul]
    · simp [Matrix.diagonal, h]
  have heq : approximation W p = Unitary.conjStarAlgAut ℂ _ U (diagonal d) := by
    rw [← hdiag, map_add, map_smul, map_smul, map_one, ← hWdiag]
    rfl
  rw [heq, Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]
  change (∀ i, 0 ≤ ((p * hW.eigenvalues i + c : ℝ) : ℂ)) ↔ _
  simp only [Complex.zero_le_real]
  constructor
  · exact fun h => h j
  · exact fun h i => h.trans (add_le_add (mul_le_mul_of_nonneg_left (hmin i) hp) le_rfl)

/-- Equation (5), with the source's convention that p is the weight of W. -/
theorem approximation_posSemidef_iff_le_threshold [Nonempty I]
    {W : Matrix I I ℂ} (hW : W.IsHermitian) (j : I)
    (hmin : ∀ i, hW.eigenvalues j ≤ hW.eigenvalues i)
    (hneg : hW.eigenvalues j < 0) {p : ℝ} (hp : 0 ≤ p) :
    (approximation W p).PosSemidef ↔
      p ≤ 1 / (1 + (Fintype.card I : ℝ) * |hW.eigenvalues j|) := by
  have hd : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden : 0 < 1 + (Fintype.card I : ℝ) * |hW.eigenvalues j| := by positivity
  rw [approximation_posSemidef_iff hW j hmin hp, le_div_iff₀ hden, abs_of_neg hneg]
  constructor <;> intro h
  · have hm := mul_nonneg hd.le h
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at hm
    nlinarith
  · apply nonneg_of_mul_nonneg_right _ hd
    rw [mul_add, mul_div_cancel₀ _ hd.ne']
    nlinarith

end Approximation

/-- The normalized quadratic contribution in Eq. (15). The parameter t
includes the sign and the sine of the phase. -/
noncomputable def quadraticContribution (b t : ℝ) (δ₁ δ₂ ω₁ ω₂ : ℂ) : ℝ :=
  (2 * (‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) +
    (b + b⁻¹ - 1) * (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2) +
    2 * (2 * Real.sqrt b / (1 + b)) * (t * (δ₂ * ω₂).im)) /
  ((1 + ‖δ₁‖ ^ 2 + ‖δ₂‖ ^ 2) * (1 + ‖ω₁‖ ^ 2 + ‖ω₂‖ ^ 2))

/-- The quadratic contribution is strictly positive away from the zero
perturbation for every b in the parameter range, as in Eqs. (16)–(18). -/
theorem quadraticContribution_pos {b t : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (ht : |t| ≤ 1)
    (δ₁ δ₂ ω₁ ω₂ : ℂ) (hne : ¬ (δ₁ = 0 ∧ δ₂ = 0 ∧ ω₁ = 0 ∧ ω₂ = 0)) :
    0 < quadraticContribution b t δ₁ δ₂ ω₁ ω₂ := by
  let c := b + b⁻¹ - 1
  let r := 2 * Real.sqrt b / (1 + b)
  have hc : 1 < c := by
    have hs : 0 < (b - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hb1)
    have hinv := mul_inv_cancel₀ hb.ne'
    apply lt_of_mul_lt_mul_left _ hb.le
    change b * 1 < b * (b + b⁻¹ - 1)
    nlinarith
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hb.le, sq_nonneg (Real.sqrt b - 1)]
  have hcross : -(‖δ₂‖ * ‖ω₂‖) ≤ t * (δ₂ * ω₂).im := by
    apply neg_le_of_abs_le
    rw [abs_mul, ← norm_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
      (by simpa only [one_mul] using Complex.abs_im_le_norm (δ₂ * ω₂))
  have hcpos : 0 < c - r := sub_pos.mpr (hr.trans_lt hc)
  have hbound := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2 * r by positivity)
  have hsq := mul_nonneg hr0 (sq_nonneg (‖δ₂‖ - ‖ω₂‖))
  have hmass : 0 < (‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) + (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2) := by
    by_contra! h
    apply hne
    exact ⟨norm_eq_zero.mp (by nlinarith [norm_nonneg δ₁]),
      norm_eq_zero.mp (by nlinarith [norm_nonneg δ₂]),
      norm_eq_zero.mp (by nlinarith [norm_nonneg ω₁]),
      norm_eq_zero.mp (by nlinarith [norm_nonneg ω₂])⟩
  have hstrict : 0 < 2 * (‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) +
      (c - r) * (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2) := by
    have hmin : 0 < min 2 (c - r) := lt_min (by norm_num) hcpos
    calc
      0 < min 2 (c - r) * ((‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) + (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2)) :=
        mul_pos hmin hmass
      _ ≤ 2 * (‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) + (c - r) * (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  unfold quadraticContribution
  apply div_pos _ (by positivity)
  change 0 < 2 * (‖δ₁‖ ^ 2 + ‖ω₁‖ ^ 2) + c * (‖δ₂‖ ^ 2 + ‖ω₂‖ ^ 2) +
    2 * r * (t * (δ₂ * ω₂).im)
  linarith [hbound, hsq]

end QatlibQuantumEntanglement.Papers.SpaOptimal13
