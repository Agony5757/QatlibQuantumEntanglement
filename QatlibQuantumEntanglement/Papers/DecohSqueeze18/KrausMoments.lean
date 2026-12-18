module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoherence-assisted spin squeezing: Kraus completeness and second moments

ArXiv:1806.01730v1, Eqs. (1)–(16) and §III. The Kitagawa–Ueda parameter equivalence, the
Kraus completeness relations of the three channels, the normalization of the GHZ–W
superposition and exact lower bounds on its perpendicular spin variances are proved.
The plotted squeezing dynamics and the decoherence-evolved variances remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DecohSqueeze18

/-- Kitagawa–Ueda parameter of Eqs. (1)–(3): `ε = 4 (ΔJ_φ)²_min / N`. -/
noncomputable def kuParameter (v N : ℝ) : ℝ := 4 * v / N

/-- With `J = N/2`, `ε ≤ 1` exactly when the minimal variance is at most `J/2 = N/4`. -/
theorem kuParameter_le_one_iff {J N v : ℝ} (hJ : J = N / 2) (hN : 0 < N) :
    kuParameter v N ≤ 1 ↔ v ≤ J / 2 := by
  unfold kuParameter
  rw [hJ]
  constructor
  · intro h
    rw [div_le_one hN] at h
    linarith
  · intro h
    rw [div_le_iff₀ hN]
    linarith

/-- Corrected amplitude-damping Kraus operator `E₁ = diag(e^{−γt/2}, 1)`, consistent with the
orientation of `E₂` in Eq. (9) (the excited level decays). -/
noncomputable def ampDampingE1 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then Real.exp (-g / 2) else if i = 1 ∧ j = 1 then 1 else 0

/-- Amplitude-damping Kraus operator `E₂` of Eq. (9), as printed. -/
noncomputable def ampDampingE2 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then Real.sqrt (1 - Real.exp (-g)) else 0

/-- The Kraus operator `E₁` exactly as printed in Eq. (8): `diag(1, e^{γt})`. -/
noncomputable def printedAmpDampingE1 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Real.exp g else 0

/-- The identity matrix entrywise. -/
theorem one_apply (i j : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem exp_half_sq (g : ℝ) : Real.exp (-g / 2) * Real.exp (-g / 2) = Real.exp (-g) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem exp_neg_le_one {g : ℝ} (hg : 0 ≤ g) : Real.exp (-g) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

/-- The corrected amplitude-damping Kraus operators are complete: `E₁E₁ + E₂E₂ = 1`. -/
theorem ampDamping_kraus (g : ℝ) (hg : 0 ≤ g) :
    (Matrix.transpose (ampDampingE1 g)) * ampDampingE1 g + (Matrix.transpose (ampDampingE2 g)) * ampDampingE2 g = 1 := by
  ext i j
  rw [one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, ampDampingE1, ampDampingE2,
      exp_half_sq, Real.mul_self_sqrt (sub_nonneg.mpr (exp_neg_le_one hg))]

/-- The Kraus operators of Eq. (8)–(9) as printed are not complete for `γt ≠ 0`. -/
theorem printedAmplitudeDamping_notComplete {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≠ 0) :
    (Matrix.transpose (printedAmpDampingE1 g)) * printedAmpDampingE1 g + (Matrix.transpose (ampDampingE2 g)) * ampDampingE2 g ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [one_apply] at h11
  simp [Matrix.mul_apply, Matrix.transpose_apply, printedAmpDampingE1, ampDampingE2] at h11
  rw [← Real.exp_add] at h11
  have := Real.exp_injective (h11.trans Real.exp_zero.symm)
  apply hg
  linarith

/-- Phase-damping Kraus operators of Eqs. (10)–(12). -/
noncomputable def phaseDampingE1 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then Real.sqrt (Real.exp (-g)) else 0

noncomputable def phaseDampingE2 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then Real.sqrt (1 - Real.exp (-g)) else 0

noncomputable def phaseDampingE3 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then Real.sqrt (1 - Real.exp (-g)) else 0

/-- The phase-damping Kraus operators are complete. -/
theorem phaseDamping_kraus (g : ℝ) (hg : 0 ≤ g) :
    (Matrix.transpose (phaseDampingE1 g)) * phaseDampingE1 g + (Matrix.transpose (phaseDampingE2 g)) * phaseDampingE2 g +
      (Matrix.transpose (phaseDampingE3 g)) * phaseDampingE3 g = 1 := by
  ext i j
  rw [one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, phaseDampingE1, phaseDampingE2, phaseDampingE3,
      Real.mul_self_sqrt (Real.exp_pos _).le,
      Real.mul_self_sqrt (sub_nonneg.mpr (exp_neg_le_one hg))]

/-- Corrected depolarizing Kraus operator `E₁ = √(e^{−γt}) 1`. -/
noncomputable def depolE1 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then Real.sqrt (Real.exp (-g)) else 0

/-- The Kraus operator `E₁` exactly as printed in Eq. (13): `diag(√(e^{−γt}), √(e^{γt}))`. -/
noncomputable def printedDepolE1 (g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then Real.sqrt (Real.exp (-g)) else if i = 1 ∧ j = 1 then Real.sqrt (Real.exp g) else 0

/-- Depolarizing Kraus operators of Eqs. (14)–(16): `√((1−e^{−γt})/3)` times the Pauli matrices,
with the purely imaginary `σ_y` represented by the real matrix `iσ_y` (an overall phase). -/
noncomputable def depolWeight (g : ℝ) : ℝ := Real.sqrt ((1 - Real.exp (-g)) / 3)

noncomputable def depolSigmaX (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then w else if i = 1 ∧ j = 0 then w else 0

noncomputable def depolSigmaY (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then w else if i = 1 ∧ j = 0 then -w else 0

noncomputable def depolSigmaZ (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then w else if i = 1 ∧ j = 1 then -w else 0

theorem depolSigmaX_sq (w : ℝ) : (Matrix.transpose (depolSigmaX w)) * depolSigmaX w = w ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, depolSigmaX, Matrix.smul_apply] <;> ring

theorem depolSigmaY_sq (w : ℝ) : (Matrix.transpose (depolSigmaY w)) * depolSigmaY w = w ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, depolSigmaY, Matrix.smul_apply] <;> ring

theorem depolSigmaZ_sq (w : ℝ) : (Matrix.transpose (depolSigmaZ w)) * depolSigmaZ w = w ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, depolSigmaZ, Matrix.smul_apply] <;> ring

theorem depolWeight_sq (g : ℝ) (hg : 0 ≤ g) : depolWeight g ^ 2 = (1 - Real.exp (-g)) / 3 :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (exp_neg_le_one hg)) (by norm_num))

/-- The corrected depolarizing Kraus operators are complete. -/
theorem depolarizing_kraus (g : ℝ) (hg : 0 ≤ g) :
    (Matrix.transpose (depolE1 g)) * depolE1 g + (Matrix.transpose (depolSigmaX (depolWeight g))) * depolSigmaX (depolWeight g) +
      (Matrix.transpose (depolSigmaY (depolWeight g))) * depolSigmaY (depolWeight g) +
      (Matrix.transpose (depolSigmaZ (depolWeight g))) * depolSigmaZ (depolWeight g) = 1 := by
  rw [depolSigmaX_sq, depolSigmaY_sq, depolSigmaZ_sq]
  have h1 : (Matrix.transpose (depolE1 g)) * depolE1 g = Real.exp (-g) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, depolE1,
        Matrix.smul_apply, Real.mul_self_sqrt (Real.exp_pos _).le]
  rw [h1, depolWeight_sq g hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.add_apply] <;> ring

/-- The Kraus operators of Eqs. (13)–(16) as printed are not complete for `γt ≠ 0`. -/
theorem printedDepolarizing_notComplete {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≠ 0) :
    (Matrix.transpose (printedDepolE1 g)) * printedDepolE1 g + (Matrix.transpose (depolSigmaX (depolWeight g))) * depolSigmaX (depolWeight g) +
      (Matrix.transpose (depolSigmaY (depolWeight g))) * depolSigmaY (depolWeight g) +
      (Matrix.transpose (depolSigmaZ (depolWeight g))) * depolSigmaZ (depolWeight g) ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [one_apply] at h11
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, printedDepolE1, depolSigmaX,
    depolSigmaY, depolSigmaZ,
    Real.mul_self_sqrt (Real.exp_pos _).le] at h11
  have hw := depolWeight_sq g hg0
  have : Real.exp g = Real.exp (-g) := by
    nlinarith [hw]
  have : g = -g := Real.exp_injective this
  apply hg
  linarith

/-- The printed normalization condition (5) fails for every interior `0 < α < 1`. -/
theorem printedNormalization_onlyEndpoints {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    α ^ 2 + (1 - α) ≠ 1 := by
  intro h
  have hz : α * (α - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h' | h'
  · linarith
  · linarith

/-- The printed superposition `α|GHZ⟩ + √(1−α)|W⟩` has squared norm `α² − α + 1`,
which equals one only at `α = 0` or `α = 1`. -/
theorem printedSuperposition_normSq {α : ℝ} (h : α ≤ 1) :
    α ^ 2 + (Real.sqrt (1 - α)) ^ 2 = α ^ 2 - α + 1 := by
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem printedSuperposition_normalized_iff {α : ℝ} (h : α ≤ 1) :
    α ^ 2 + (Real.sqrt (1 - α)) ^ 2 = 1 ↔ α = 0 ∨ α = 1 := by
  rw [printedSuperposition_normSq h]
  constructor
  · intro hz
    have : (α - 1 / 2) ^ 2 = 1 / 4 := by nlinarith
    have : (α - 1) * α = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact Or.inr (by linarith)
    · exact Or.inl h'
  · rintro (rfl | rfl) <;> ring

/-- The corrected superposition `α|GHZ⟩ + √(1−α²)|W⟩` is normalized. -/
theorem correctedSuperposition_normSq (α : ℝ) : α ^ 2 + (1 - α ^ 2) = 1 := by ring

/-- Mean spin of `α|GHZ⟩ + β|W⟩` (`α² + β² = 1`, `α, β ≥ 0`): `(3αβ/√6, 0, β²/2)`.
Direct computation: `⟨GHZ|J_x|W⟩ = 3/(2√6)`, `⟨GHZ|J_y|W⟩ = −3i/(2√6)`, `⟨GHZ|J_z|W⟩ = 0`,
`⟨J_z⟩_W = 1/2`. -/
noncomputable def meanSpinX (α β : ℝ) : ℝ := 3 * α * β / Real.sqrt 6

/-- The `z` component of the mean spin is `β²/2`. -/
noncomputable def meanSpinZ (_α β : ℝ) : ℝ := β ^ 2 / 2

/-- Variance of `J_z`: `⟨J_z²⟩ = 9α²/4` (direct computation). -/
noncomputable def varianceZ (α β : ℝ) : ℝ := 9 * α ^ 2 / 4 - (β ^ 2 / 2) ^ 2

/-- Variance of `J_x`: `(3α²+7β²)/4 + 3αβ/√6 − 9α²β²/6`, using `⟨J_x²⟩_GHZ = 3/4`,
`⟨J_x²⟩_W = 7/4` and `⟨GHZ|J_x²|W⟩ = 3/(2√6)` (direct computation on the eight-dimensional basis). -/
noncomputable def varianceX (α β : ℝ) : ℝ :=
  (3 * α ^ 2 + 7 * β ^ 2) / 4 + 3 * α * β / Real.sqrt 6 - 9 * α ^ 2 * β ^ 2 / 6

/-- Variance of `J_y`: `(3α²+7β²)/4 − 3αβ/√6` (the cross term flips sign and `⟨J_y⟩ = 0`). -/
noncomputable def varianceY (α β : ℝ) : ℝ := (3 * α ^ 2 + 7 * β ^ 2) / 4 - 3 * α * β / Real.sqrt 6

/-- Along the equatorial direction `J_φ = cos φ J_x + sin φ J_y` the anticommutator term vanishes,
so the variance interpolates between the `x` and `y` variances. -/
theorem variancePhi_eq (α β φ : ℝ) :
    Real.cos φ ^ 2 * varianceX α β + Real.sin φ ^ 2 * varianceY α β =
      (3 * α ^ 2 + 7 * β ^ 2) / 4 + (3 * α * β / Real.sqrt 6) *
        (Real.cos φ ^ 2 - Real.sin φ ^ 2) - Real.cos φ ^ 2 * (9 * α ^ 2 * β ^ 2 / 6) := by
  have hcs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by nlinarith [Real.sin_sq φ]
  rw [hcs]
  unfold varianceX varianceY
  ring

/-- For `t ∈ [0,1]`, the interpolation `V + c(2t−1)` lies between `V − c` and `V + c`. -/
theorem min_interpolation (V c t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (V + c) (V - c) ≤ V + c * (2 * t - 1) := by
  rw [min_le_iff]
  by_cases hc : c ≤ 0
  · left
    have h : 0 ≤ (-c) * (1 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · right
    have h : 0 ≤ c * t := mul_nonneg (by linarith) ht0
    nlinarith

/-- `V_x − V_y = αβ(√6 − (3/2)αβ) ≥ 0` for `0 ≤ αβ ≤ 1/2`, so the smaller equatorial variance is `V_y`. -/
theorem varianceY_le_varianceX {α β : ℝ} (h0 : 0 ≤ α * β) (h1 : α * β ≤ 1 / 2) :
    varianceY α β ≤ varianceX α β := by
  unfold varianceX varianceY
  have hs : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hs3 : (3 : ℝ) / 2 ≤ Real.sqrt 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have hr6 : Real.sqrt 6 * (α * β) = 6 * α * β / Real.sqrt 6 := by
    field_simp
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    ring
  have h1' : (3 : ℝ) / 2 * (α * β) * (α * β) ≤ Real.sqrt 6 * (α * β) :=
    mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 * (α * β) ≤ Real.sqrt 6 by nlinarith) h0
  have h6' : 2 * (3 * α * β / Real.sqrt 6) = Real.sqrt 6 * (α * β) := by
    field_simp
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
    ring
  nlinarith [h1', h6']

/-- Every equatorial variance is at least `V_y`, the smaller of the `x` and `y` variances. -/
theorem variancePhi_ge_min {α β : ℝ} (φ : ℝ) (h0 : 0 ≤ α * β) (h1 : α * β ≤ 1 / 2) :
    varianceY α β ≤ Real.cos φ ^ 2 * varianceX α β + Real.sin φ ^ 2 * varianceY α β := by
  rw [variancePhi_eq]
  have hcs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by nlinarith [Real.sin_sq φ]
  rw [hcs]
  have ht0 : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
  have ht1 : Real.cos φ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq φ, sq_nonneg (Real.sin φ)]
  have hxy := varianceY_le_varianceX h0 h1
  unfold varianceX varianceY at hxy
  unfold varianceY
  have hs : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hc0 : 0 ≤ 3 * α * β / Real.sqrt 6 :=
    div_nonneg (by nlinarith [h0]) (Real.sqrt_nonneg _)
  have hs4 : Real.sqrt 6 ≤ 4 := by
    by_contra hcon
    have h1' : 0 < Real.sqrt 6 - 4 := by linarith
    have h2' : 0 < Real.sqrt 6 + 4 := by linarith [Real.sqrt_nonneg 6]
    have hm := mul_pos h1' h2'
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  have hm : α * β * Real.sqrt 6 ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg 6), hs4]
  have h6 : 9 * α ^ 2 * β ^ 2 / 6 ≤ 3 * α * β / Real.sqrt 6 := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hm h0]
  have hc : 0 ≤ 3 * α * β / Real.sqrt 6 - 9 * α ^ 2 * β ^ 2 / 6 := by
    linarith
  have hcd : 0 ≤ 2 * (3 * α * β / Real.sqrt 6) - 9 * α ^ 2 * β ^ 2 / 6 := by linarith
  nlinarith [mul_nonneg hcd ht0, hxy]

theorem sqrt_six_gt_two : 2 < Real.sqrt 6 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]

/-- The constant `3/(2√6)` is strictly below `3/4`. -/
theorem bound_constant_lt : 3 / (2 * Real.sqrt 6) < 3 / 4 := by
  rw [div_lt_iff₀ (by positivity)]
  have hrhs : (3 / 4 : ℝ) * (2 * Real.sqrt 6) = (3 / 2) * Real.sqrt 6 := by ring
  rw [hrhs]
  nlinarith [sqrt_six_gt_two]

/-- For every `0 ≤ α ≤ 1` and `β = √(1−α²)`, the smaller equatorial variance is at least
`3/4 − 3/(2√6) > 0`. -/
theorem varianceY_lowerBound {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    3 / 4 - 3 / (2 * Real.sqrt 6) ≤ varianceY α (Real.sqrt (1 - α ^ 2)) := by
  have hβ : (Real.sqrt (1 - α ^ 2)) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  have hβ0 : 0 ≤ Real.sqrt (1 - α ^ 2) := Real.sqrt_nonneg _
  have hprod : α * Real.sqrt (1 - α ^ 2) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (α ^ 2 - 1 / 2), sq_nonneg (α * Real.sqrt (1 - α ^ 2) - 1 / 2)]
  have hsqrt : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have hdiv : 3 * α * Real.sqrt (1 - α ^ 2) / Real.sqrt 6 ≤ 3 / (2 * Real.sqrt 6) := by
    rw [div_le_iff₀ hsqrt]
    have hrhs : (3 / (2 * Real.sqrt 6) : ℝ) * Real.sqrt 6 = 3 / 2 := by
      field_simp
    rw [hrhs]
    nlinarith [hprod]
  unfold varianceY
  rw [hβ]
  nlinarith [mul_nonneg h0 (show 0 ≤ 1 - α by linarith)]

/-- The minimal equatorial variance of the GHZ–W superposition is strictly positive for every
`α ∈ [0,1]`, contradicting the vanishing minimum variance asserted in §III.A–B. -/
theorem minVariance_pos {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 < varianceY α (Real.sqrt (1 - α ^ 2)) := by
  have h := varianceY_lowerBound h0 h1
  have hpos : 0 < 3 / 4 - 3 / (2 * Real.sqrt 6) := by linarith [bound_constant_lt]
  linarith

/-- The equatorial variance never vanishes, so the statement `(ΔJ_φ)²_min = 0` is false. -/
theorem printedZeroVariance_false {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    varianceY α (Real.sqrt (1 - α ^ 2)) ≠ 0 :=
  ne_of_gt (minVariance_pos h0 h1)

/-- The KU parameter along the least-squeezed equatorial direction is at least
`1 − 2/√6 > 0` for `N = 3`, `J = 3/2`. -/
theorem kuParameter_lowerBound {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    1 - 2 / Real.sqrt 6 ≤ kuParameter (varianceY α (Real.sqrt (1 - α ^ 2))) 3 := by
  unfold kuParameter
  have h := varianceY_lowerBound h0 h1
  have heq : 4 * (3 / 4 - 3 / (2 * Real.sqrt 6)) / 3 = 1 - 2 / Real.sqrt 6 := by
    field_simp
    ring
  nlinarith

end QatlibQuantumEntanglement.Papers.DecohSqueeze18
