module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-party Svetlichny signs and the scalar envelope

Singh, Sasmal and Pan, arXiv:2408.10732v1, Appendix A, Eqs. (A1) and (A3).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RobustSvet24

/-- The Appendix A expression when the last two parties are grouped. -/
noncomputable def bipartitionScore (a₀ a₁ c₀₀ c₀₁ c₁₀ c₁₁ : ℝ) : ℝ :=
  (a₀ - a₁) * c₀₀ - (a₀ + a₁) * c₀₁ -
    (a₀ + a₁) * c₁₀ - (a₀ - a₁) * c₁₁

/-- A deterministic first party gives a bound of four even when the two
remaining parties can choose a different joint sign for every input pair. -/
theorem bipartitionScore_abs_le (a₀ a₁ : Bool) (c₀₀ c₀₁ c₁₀ c₁₁ : ℝ)
    (h₀₀ : |c₀₀| ≤ 1) (h₀₁ : |c₀₁| ≤ 1) (h₁₀ : |c₁₀| ≤ 1) (h₁₁ : |c₁₁| ≤ 1) :
    |bipartitionScore (if a₀ then 1 else -1) (if a₁ then 1 else -1) c₀₀ c₀₁ c₁₀ c₁₁| ≤ 4 := by
  obtain ⟨l₀₀,u₀₀⟩ := abs_le.mp h₀₀
  obtain ⟨l₀₁,u₀₁⟩ := abs_le.mp h₀₁
  obtain ⟨l₁₀,u₁₀⟩ := abs_le.mp h₁₀
  obtain ⟨l₁₁,u₁₁⟩ := abs_le.mp h₁₁
  apply abs_le.mpr
  cases a₀ <;> cases a₁ <;> simp [bipartitionScore] <;> constructor <;> linarith

/-- The grouped bound is attained by a choice of deterministic signs. -/
theorem bipartitionScore_sharp : bipartitionScore 1 1 1 (-1) (-1) 1 = 4 := by
  norm_num [bipartitionScore]

/-- Squaring the unscaled sum and difference of involutions gives constant
two and the signed anticommutator term. -/
theorem involution_squares {R : Type*} [Ring R] (a b : R)
    (ha : a * a = 1) (hb : b * b = 1) :
    (a + b) * (a + b) = 2 + (a * b + b * a) ∧
    (a - b) * (a - b) = 2 - (a * b + b * a) := by
  constructor
  · calc
      (a + b) * (a + b) = a * a + b * b + (a * b + b * a) := by noncomm_ring
      _ = 2 + (a * b + b * a) := by rw [ha, hb, one_add_one_eq_two]
  · calc
      (a - b) * (a - b) = a * a + b * b - (a * b + b * a) := by noncomm_ring
      _ = 2 - (a * b + b * a) := by rw [ha, hb, one_add_one_eq_two]

/-- Appendix A's norm envelope with the squared-involution constant. -/
noncomputable def envelope (t : ℝ) : ℝ :=
  2 * (Real.sqrt (2 - t) + Real.sqrt (2 + t))

/-- Squared radical lengths sum to four, so their equal-length configuration
gives the exact upper envelope. -/
theorem envelope_le (t : ℝ) (h₀ : -2 ≤ t) (h₁ : t ≤ 2) :
    envelope t ≤ 4 * Real.sqrt 2 := by
  have hm := Real.sq_sqrt (sub_nonneg.mpr h₁)
  have hp := Real.sq_sqrt (show 0 ≤ 2 + t by linarith)
  have htwo := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hd := sq_nonneg (Real.sqrt (2 - t) - Real.sqrt (2 + t))
  have hs : (Real.sqrt (2 - t) + Real.sqrt (2 + t)) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    nlinarith only [hm, hp, htwo, hd]
  have hr : Real.sqrt (2 - t) + Real.sqrt (2 + t) ≤ 2 * Real.sqrt 2 :=
    (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp hs
  unfold envelope
  linarith

/-- Equality of the scalar envelope is equivalent to vanishing of its
anticommutator expectation parameter. -/
theorem envelope_eq_iff (t : ℝ) (h₀ : -2 ≤ t) (h₁ : t ≤ 2) :
    envelope t = 4 * Real.sqrt 2 ↔ t = 0 := by
  constructor
  · intro h
    have hm := Real.sq_sqrt (sub_nonneg.mpr h₁)
    have hp := Real.sq_sqrt (show 0 ≤ 2 + t by linarith)
    have htwo := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have hs : Real.sqrt (2 - t) + Real.sqrt (2 + t) = 2 * Real.sqrt 2 := by
      unfold envelope at h
      linarith
    have hs2 := congrArg (fun x : ℝ => x ^ 2) hs
    have hd : (Real.sqrt (2 - t) - Real.sqrt (2 + t)) ^ 2 = 0 := by
      nlinarith only [hm, hp, htwo, hs2]
    have he := sq_eq_zero_iff.mp hd
    rw [sub_eq_zero] at he
    rw [he] at hm
    linarith
  · rintro rfl
    unfold envelope
    rw [sub_zero, add_zero]
    ring

/-- The literal radicals printed in (A3) give four at zero expectation,
which differs from the claimed value. -/
theorem printed_radicals_at_zero :
    let t : ℝ := 0
    2 * (Real.sqrt (1 - t) + Real.sqrt (1 + t)) ≠ 4 * Real.sqrt 2 := by
  dsimp
  rw [sub_zero, add_zero, Real.sqrt_one]
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  intro h
  have he : Real.sqrt 2 = 1 := by linarith
  rw [he] at hs
  norm_num at hs

end QatlibQuantumEntanglement.Papers.RobustSvet24
