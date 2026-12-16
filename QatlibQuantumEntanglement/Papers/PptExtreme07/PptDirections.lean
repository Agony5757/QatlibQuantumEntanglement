module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.PseudoInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kernel restrictions on finite PPT line segments

Leinaas, Myrheim and Ovrum, arXiv:0704.3348v1, Eqs. (6)–(8) and (14).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptExtreme07

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

/-- Equation (8). The kernel of a strictly positive weighted sum of two
positive semidefinite operators is precisely their common kernel. -/
theorem positive_combination_mulVec_eq_zero_iff {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v : I → ℂ) :
    ((a : ℂ) • X + (b : ℂ) • Y) *ᵥ v = 0 ↔ X *ᵥ v = 0 ∧ Y *ᵥ v = 0 := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  constructor
  · intro hz
    have hq := congrArg (fun x => star v ⬝ᵥ x) hz
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
      smul_eq_mul] at hq
    have ha0 : 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re := (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).1
    have hb0 : 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg v)).1
    have hqre := congrArg Complex.re hq
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at hqre
    have hx : (star v ⬝ᵥ (X *ᵥ v)).re = 0 := by
      by_contra hne
      have hpos := mul_pos ha (lt_of_le_of_ne ha0 (Ne.symm hne))
      linarith [mul_nonneg hb.le hb0]
    have hy : (star v ⬝ᵥ (Y *ᵥ v)).re = 0 := by
      by_contra hne
      have hpos := mul_pos hb (lt_of_le_of_ne hb0 (Ne.symm hne))
      linarith [mul_nonneg ha.le ha0]
    exact ⟨hX.dotProduct_mulVec_zero_iff.mp
      (Complex.ext hx ((Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).2.symm)),
      hY.dotProduct_mulVec_zero_iff.mp
      (Complex.ext hy ((Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg v)).2.symm))⟩
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

section SupportedDirections

variable [DecidableEq I]

private theorem sub_support_mul_eq_zero {X : Matrix I I ℂ} (hX : X.IsHermitian) :
    X * (1 - X * pinv X) = 0 := by
  rw [mul_pinv_comm hX, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul hX, sub_self]

private theorem support_sandwich {X D : Matrix I I ℂ} (hX : X.IsHermitian)
    (hD : D.IsHermitian) (hker : ∀ v, X *ᵥ v = 0 → D *ᵥ v = 0) :
    (X * pinv X) * D * (X * pinv X) = D := by
  let P := X * pinv X
  have hz : D * (1 - P) = 0 := by
    ext i j
    have hcol := hker ((1 - P) *ᵥ Pi.single j 1) (by
      rw [Matrix.mulVec_mulVec, sub_support_mul_eq_zero hX, Matrix.zero_mulVec])
    have hentry := congrFun hcol i
    change (D *ᵥ (1 - P).col j) i = 0
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
      using hentry
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  have hPH : Pᴴ = P := (isHermitian_mul_pinv hX).eq
  have hleft : P * D = D := by
    have hadj := congrArg Matrix.conjTranspose hz
    simpa only [Matrix.conjTranspose_mul, hD.eq, hPH] using hadj.symm
  change P * D * P = D
  rw [hleft, ← hz]

private theorem posSemidef_one_add_sub_of_norm_le {M : Matrix I I ℂ}
    (hM : M.IsHermitian) (hnorm : ‖M‖ ≤ 1) :
    (1 + M).PosSemidef ∧ (1 - M).PosSemidef := by
  have hhi := (Matrix.isHermitian_iff_isSelfAdjoint.mp hM).le_algebraMap_norm_self M
  have hlo := (Matrix.isHermitian_iff_isSelfAdjoint.mp hM).neg_algebraMap_norm_le_self M
  have hbound : algebraMap ℝ (Matrix I I ℂ) ‖M‖ ≤ 1 := by
    simpa only [map_one] using (algebraMap_mono (α := ℝ) (β := Matrix I I ℂ)) hnorm
  have hplus : (0 : Matrix I I ℂ) ≤ M - (-1) := sub_nonneg.mpr ((neg_le_neg hbound).trans hlo)
  rw [sub_neg_eq_add, add_comm] at hplus
  exact ⟨hplus.posSemidef, (sub_nonneg.mpr (hhi.trans hbound)).posSemidef⟩

/-- The support condition in Eq. (14) makes both signs feasible whenever
the rescaled direction in pseudoinverse square-root coordinates has norm at most one. -/
theorem supported_direction_posSemidef {X D : Matrix I I ℂ}
    (hX : X.PosSemidef) (hD : D.IsHermitian)
    (hker : ∀ v, X *ᵥ v = 0 → D *ᵥ v = 0) (t : ℝ)
    (hnorm : ‖t • (pinvSqrt X * D * pinvSqrt X)‖ ≤ 1) :
    (X + t • D).PosSemidef ∧ (X - t • D).PosSemidef := by
  let G := pinvSqrt X
  let S := psqrt X
  have hG : Gᴴ = G := (isHermitian_pinvSqrt hX).eq
  have hS : Sᴴ = S := (isHermitian_psqrt hX).eq
  have hdir : (t • (G * D * G)).IsHermitian := by
    change (t • (G * D * G))ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hG, hD.eq, Matrix.mul_assoc]
  obtain ⟨ha, hb⟩ := posSemidef_one_add_sub_of_norm_le hdir hnorm
  have hbase : S * S = X := psqrt_mul_psqrt hX
  have hpert : S * (G * D * G) * S = D := by
    calc
      _ = (S * G) * D * (G * S) := by simp only [Matrix.mul_assoc]
      _ = D := by
        rw [show S * G = X * pinv X from psqrt_mul_pinvSqrt hX,
          show G * S = X * pinv X from pinvSqrt_mul_psqrt hX]
        exact support_sandwich hX.isHermitian hD hker
  have hplus := ha.mul_mul_conjTranspose_same S
  have hminus := hb.mul_mul_conjTranspose_same S
  rw [hS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    hbase, hpert] at hplus
  rw [hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    hbase, hpert] at hminus
  exact ⟨hplus, hminus⟩

end SupportedDirections

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A finite bipartite density matrix with positive partial transpose. -/
def PptDensity (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ρ.PosSemidef ∧ (partialTransposeRef ρ).PosSemidef ∧ ρ.trace = 1

/-- The difference of two finite PPT endpoints lies in the two support
spaces determined by their strictly weighted mixture, expressed using kernels. -/
theorem difference_annihilates_both_kernels
    {X Y : Matrix (A × B) (A × B) ℂ} (hX : PptDensity X) (hY : PptDensity Y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let ρ := (a : ℂ) • X + (b : ℂ) • Y
    (∀ v, ρ *ᵥ v = 0 → (X - Y) *ᵥ v = 0) ∧
    (∀ v, partialTransposeRef ρ *ᵥ v = 0 → partialTransposeRef (X - Y) *ᵥ v = 0) := by
  dsimp only
  constructor
  · intro v hv
    obtain ⟨hx, hy⟩ := (positive_combination_mulVec_eq_zero_iff hX.1 hY.1 ha hb v).mp hv
    rw [Matrix.sub_mulVec, hx, hy, sub_zero]
  · intro v hv
    change ((a : ℂ) • partialTransposeRef X + (b : ℂ) • partialTransposeRef Y) *ᵥ v = 0 at hv
    obtain ⟨hx, hy⟩ := (positive_combination_mulVec_eq_zero_iff hX.2.1 hY.2.1 ha hb v).mp hv
    change (partialTransposeRef X - partialTransposeRef Y) *ᵥ v = 0
    rw [Matrix.sub_mulVec, hx, hy, sub_zero]

variable [DecidableEq A] [DecidableEq B]

/-- Normalized endpoints of a sufficiently small supported PPT perturbation. -/
theorem exists_ppt_endpoints_of_supported {ρ D : Matrix (A × B) (A × B) ℂ}
    (hρ : PptDensity ρ) (hD : D.IsHermitian) (htr : D.trace = 0)
    (hker : ∀ v, ρ *ᵥ v = 0 → D *ᵥ v = 0)
    (hkerPT : ∀ v, partialTransposeRef ρ *ᵥ v = 0 → partialTransposeRef D *ᵥ v = 0) :
    ∃ t : ℝ, 0 < t ∧ PptDensity (ρ + t • D) ∧ PptDensity (ρ - t • D) := by
  let C := pinvSqrt ρ * D * pinvSqrt ρ
  let E := pinvSqrt (partialTransposeRef ρ) * partialTransposeRef D *
    pinvSqrt (partialTransposeRef ρ)
  let t := 1 / (1 + ‖C‖ + ‖E‖)
  have hden : 0 < 1 + ‖C‖ + ‖E‖ := by positivity
  have ht : 0 < t := one_div_pos.mpr hden
  have hC : ‖t • C‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change 1 / (1 + ‖C‖ + ‖E‖) * ‖C‖ ≤ 1
    rw [div_mul_eq_mul_div, mul_comm 1, mul_one, div_le_iff₀ hden, one_mul]
    linarith [norm_nonneg E]
  have hE : ‖t • E‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change 1 / (1 + ‖C‖ + ‖E‖) * ‖E‖ ≤ 1
    rw [div_mul_eq_mul_div, mul_comm 1, mul_one, div_le_iff₀ hden, one_mul]
    linarith [norm_nonneg C]
  have hDPT : (partialTransposeRef D).IsHermitian := by
    ext i j
    exact congrFun (congrFun hD.eq (j.1, i.2)) (i.1, j.2)
  have hpos := supported_direction_posSemidef hρ.1 hD hker t hC
  have hPT := supported_direction_posSemidef hρ.2.1 hDPT hkerPT t hE
  refine ⟨t, ht, ⟨hpos.1, hPT.1, ?_⟩, ⟨hpos.2, hPT.2, ?_⟩⟩
  · simp [Matrix.trace_add, Matrix.trace_smul, hρ.2.2, htr]
  · simp [Matrix.trace_sub, Matrix.trace_smul, hρ.2.2, htr]

/-- A state is extreme when every strict two-point convex decomposition
inside the finite PPT state set has equal endpoints. -/
def PptExtreme (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ X Y : Matrix (A × B) (A × B) ℂ, PptDensity X → PptDensity Y →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ρ = (a : ℂ) • X + (b : ℂ) • Y → X = Y

/-- The source's finite PPT extremality test in Eq. (14), expressed as
annihilation of the kernels of the state and its partial transpose. -/
theorem pptExtreme_iff_supported_traceless_eq_zero {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : PptDensity ρ) :
    PptExtreme ρ ↔ ∀ D : Matrix (A × B) (A × B) ℂ, D.IsHermitian → D.trace = 0 →
      (∀ v, ρ *ᵥ v = 0 → D *ᵥ v = 0) →
      (∀ v, partialTransposeRef ρ *ᵥ v = 0 → partialTransposeRef D *ᵥ v = 0) → D = 0 := by
  constructor
  · intro hext D hD htr hker hkerPT
    obtain ⟨t, ht, hp, hm⟩ := exists_ppt_endpoints_of_supported hρ hD htr hker hkerPT
    have hmid : (1 / 2 : ℂ) • (ρ + t • D) + (1 / 2 : ℂ) • (ρ - t • D) = ρ := by
      rw [← smul_add, show ρ + t • D + (ρ - t • D) = ρ + ρ by abel, smul_add, ← add_smul]
      norm_num
    have heq := hext _ _ hp hm (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hmid.symm)
    have hz : (2 : ℝ) • (t • D) = 0 := by
      rw [two_smul]
      apply add_right_cancel (b := ρ - t • D)
      calc
        _ = ρ + t • D := by abel
        _ = 0 + (ρ - t • D) := by rw [heq, zero_add]
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left ht.ne'
  · intro h X Y hX hY a b ha hb _ hm
    have hker := difference_annihilates_both_kernels hX hY ha hb
    dsimp only at hker
    rw [← hm] at hker
    have htr : (X - Y).trace = 0 := by rw [Matrix.trace_sub, hX.2.2, hY.2.2, sub_self]
    exact sub_eq_zero.mp (h _ (hX.1.isHermitian.sub hY.1.isHermitian) htr hker.1 hker.2)

end QatlibQuantumEntanglement.Papers.PptExtreme07
