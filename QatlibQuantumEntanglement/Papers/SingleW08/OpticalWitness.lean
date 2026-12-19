module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-photon W-state cascades and efficiency thresholds

ArXiv:0803.1232v3, Eqs. (10)–(17). The adjacent-beam-splitter coefficients
are normalized by induction, and the asymmetric and phase examples are exact.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SingleW08

/-- Coefficients produced by the adjacent-beam-splitter cascade. -/
noncomputable def cascade : List ℝ → List ℝ
  | [] => [1]
  | [θ] => [Real.sin θ, Real.cos θ]
  | θ :: rest => Real.sin θ :: (cascade rest).map (fun x => Real.cos θ * x)

/-- Sum of squared amplitudes of a real vector. -/
def normSq (xs : List ℝ) : ℝ := (xs.map (fun x => x ^ 2)).sum

/-- Scaling every amplitude scales its squared norm by the square of the factor. -/
theorem normSq_scale (c : ℝ) (xs : List ℝ) :
    normSq (xs.map (fun x => c * x)) = c ^ 2 * normSq xs := by
  induction xs with
  | nil => norm_num [normSq]
  | cons x xs ih =>
    change (c * x) ^ 2 + normSq (xs.map (fun y => c * y)) =
      c ^ 2 * (x ^ 2 + normSq xs)
    rw [ih, mul_pow]
    ring

/-- Every cascade has unit total excitation probability. -/
theorem cascade_normSq : ∀ θs : List ℝ, normSq (cascade θs) = 1 := by
  intro θs
  induction θs with
  | nil => norm_num [cascade, normSq]
  | cons θ rest ih =>
    cases rest with
    | nil =>
      simp [cascade, normSq, Real.sin_sq_add_cos_sq]
    | cons θ' rest' =>
      change Real.sin θ ^ 2 + normSq ((cascade (θ' :: rest')).map (fun x => Real.cos θ * x)) = 1
      rw [normSq_scale, ih]
      simp [Real.sin_sq_add_cos_sq]

/-- The last splitting has the familiar sine/cosine pair. -/
theorem cascade_two (θ : ℝ) : cascade [θ] = [Real.sin θ, Real.cos θ] := by
  rfl

/-- Two splitters give the three coefficients from Eq. (11). -/
theorem cascade_three (θ φ : ℝ) :
    cascade [θ, φ] = [Real.sin θ, Real.cos θ * Real.sin φ, Real.cos θ * Real.cos φ] := by
  simp [cascade]

/-- The cascade has one more coefficient than its number of splitters. -/
theorem cascade_length : ∀ θs : List ℝ, (cascade θs).length = θs.length + 1 := by
  intro θs
  induction θs with
  | nil => rfl
  | cons θ rest ih =>
    cases rest with
    | nil => rfl
    | cons θ' rest' => simp [cascade, ih]

/-- Symmetric-W overlap bound used by the one-setting witness. -/
noncomputable def symmetricAlpha (N : ℕ) : ℝ := 1 - 1 / (N : ℝ)

/-- Three-party symmetric threshold. -/
theorem symmetricAlpha_three : symmetricAlpha 3 = 2 / 3 := by
  norm_num [symmetricAlpha]

/-- Optimized threshold for the asymmetric three-party example. -/
noncomputable def optimizedThreshold : ℝ := 12 - 8 * Real.sqrt 2

/-- The printed `12-8sqrt2` is exactly the optimized fidelity ratio. -/
theorem optimizedThreshold_ratio : optimizedThreshold =
    (2 / 3 : ℝ) / (1 / 2 + Real.sqrt 2 / 3) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : (1 / 2 + Real.sqrt 2 / 3 : ℝ) ≠ 0 := by positivity
  unfold optimizedThreshold
  field_simp [hd]
  nlinarith [hs]

/-- Optimization lowers the asymmetric threshold below `3/4`. -/
theorem optimizedThreshold_lt_original : optimizedThreshold < 3 / 4 := by
  have hs : (1.414 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold optimizedThreshold
  linarith

/-- The optimized threshold is positive. -/
theorem optimizedThreshold_pos : 0 < optimizedThreshold := by
  have hs : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold optimizedThreshold
  linarith

/-- Certified decimal interval for the optimized value. -/
theorem optimizedThreshold_interval :
    0.686 < optimizedThreshold ∧ optimizedThreshold < 0.687 := by
  have hlo : (1.41421 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 2 < 1.41422 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold optimizedThreshold
  constructor <;> linarith

/-- The original asymmetric reference has overlap bound `3/4`. -/
theorem asymmetric_original_threshold :
    1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by
  norm_num

/-- Fidelity overlap for two equally weighted phased branches. -/
noncomputable def phaseOverlap (z0 z1 : ℂ) : ℂ := (z0 + z1) / 2

/-- A relative phase of pi gives zero overlap for the same setting. -/
theorem phaseOverlap_opposite : phaseOverlap 1 (-1) = 0 := by
  norm_num [phaseOverlap]

/-- Two single-qubit dephasing channels with relative phase preserve unit norm squared. -/
theorem phase_pair_normSq (z : ℂ) :
    Complex.normSq z + Complex.normSq (-z) = 2 * Complex.normSq z := by
  simp
  ring

end QatlibQuantumEntanglement.Papers.SingleW08
