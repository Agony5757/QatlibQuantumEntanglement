module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resonance-scattering branches and exact preparation probabilities

ArXiv:0901.0161v2. The three-dimensional DD calculation is checked at nonzero coupling `J=2`,
while the beam-splitter normalization and near-resonance probability identities are general.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SpinNetwork09

/-- Action of the three-state DD Hamiltonian on a real vector `(v0,v1,v2)`. -/
noncomputable def ddApply (h j : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (h * v.1 - j / 2 * v.2.1,
   -j / 2 * v.1 + h * v.2.1 - j / 2 * v.2.2,
   -j / 2 * v.2.1 + h * v.2.2)

/-- The antisymmetric DD state has energy `h` for every coupling. -/
theorem dd_antisymmetric (h j : ℝ) :
    ddApply h j (1, 0, -1) = (h * 1, h * 0, h * (-1)) := by
  simp [ddApply, Prod.ext_iff]
  ring

/-- At `J=2`, the vector `(1,-sqrt(2),1)` has energy `h+sqrt(2)`. -/
theorem dd_eigen_plus (h : ℝ) :
    ddApply h 2 (1, -Real.sqrt 2, 1) =
      ((h + Real.sqrt 2) * 1, (h + Real.sqrt 2) * (-Real.sqrt 2), (h + Real.sqrt 2) * 1) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ddApply
  apply Prod.ext
  · norm_num
  · apply Prod.ext
    · nlinarith [hs]
    · ring

/-- At `J=2`, the vector `(1,sqrt(2),1)` has energy `h-sqrt(2)`. -/
theorem dd_eigen_minus (h : ℝ) :
    ddApply h 2 (1, Real.sqrt 2, 1) =
      ((h - Real.sqrt 2) * 1, (h - Real.sqrt 2) * Real.sqrt 2, (h - Real.sqrt 2) * 1) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ddApply
  apply Prod.ext
  · norm_num
  · apply Prod.ext
    · nlinarith [hs]
    · ring

/-- The general eigenvalue step specializes to `sqrt(2)` at `J=2`. -/
theorem eigenStep_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  nlinarith

/-- Concurrence for nonnegative real amplitudes. -/
noncomputable def concurrenceNN (a b : ℝ) : ℝ := 2 * a * b

/-- Normalization bounds concurrence by one. -/
theorem concurrenceNN_le_one {a b : ℝ} (hn : a ^ 2 + b ^ 2 = 1) : concurrenceNN a b ≤ 1 := by
  unfold concurrenceNN
  nlinarith [sq_nonneg (a - b)]

/-- Balanced amplitudes attain maximal concurrence. -/
theorem concurrenceNN_balanced : concurrenceNN (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold concurrenceNN
  field_simp
  nlinarith

/-- The two balanced Y-splitter branches have total success probability `1/2`. -/
theorem balanced_y_success :
    ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ^ 2 +
      ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ^ 2 = 1 / 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

/-- Near-resonant GHZ probability written with `t^(-1)`. -/
noncomputable def ghzNear (t : ℝ) (n : ℕ) : ℝ := 2 / (1 + (t⁻¹) ^ n) ^ 2

/-- Unit transmission gives the ideal GHZ probability. -/
theorem ghzNear_one (n : ℕ) : ghzNear 1 n = 1 / 2 := by
  norm_num [ghzNear]

/-- Positive-transmission form with only nonnegative powers. -/
theorem ghzNear_eq {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    ghzNear t n = 2 * (t ^ n) ^ 2 / (1 + t ^ n) ^ 2 := by
  have htn : t ^ n ≠ 0 := pow_ne_zero _ ht
  unfold ghzNear
  rw [inv_pow]
  field_simp [ht, htn]
  ring

/-- The GHZ probability never exceeds one half for `0<t<=1`. -/
theorem ghzNear_le_half {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    ghzNear t n ≤ 1 / 2 := by
  rw [ghzNear_eq ht.ne']
  have hx : 0 < t ^ n := pow_pos ht _
  have hx1 : t ^ n ≤ 1 := pow_le_one₀ ht.le ht1
  have hden : 0 < (1 + t ^ n) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- Near-resonant W probability. -/
noncomputable def wNear (t : ℝ) (n : ℕ) : ℝ := t ^ 2 / (n : ℝ)

/-- Unit transmission gives the ideal W probability `1/n`. -/
theorem wNear_one (n : ℕ) : wNear 1 n = 1 / (n : ℝ) := by
  simp [wNear]

/-- Imperfect transmission can only reduce the W success probability in the stated model. -/
theorem wNear_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : 0 < n) :
    wNear t n ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  unfold wNear
  rw [div_le_div_iff₀ hnR hnR]
  nlinarith

/-- Squared norm of one inverse arm row of the uniform `1xn` splitter. -/
noncomputable def uniformSplitNormSq (n : ℕ) : ℝ :=
  (1 / Real.sqrt (n : ℝ)) ^ 2 + ((n : ℝ) - 1) * (1 / (n : ℝ)) ^ 2 + (1 - 1 / (n : ℝ)) ^ 2

/-- The inverse uniform arm transform is normalized for every positive `n`. -/
theorem uniformSplitNormSq_eq_one {n : ℕ} (hn : 0 < n) : uniformSplitNormSq n = 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnR)
  have hs2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  unfold uniformSplitNormSq
  field_simp [hnR.ne', hs]
  nlinarith

end QatlibQuantumEntanglement.Papers.SpinNetwork09
