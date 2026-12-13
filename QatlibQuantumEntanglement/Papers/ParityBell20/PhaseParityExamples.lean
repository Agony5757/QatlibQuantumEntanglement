module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact CHSH comparison of two phase-parity correlators

Oaknin, arXiv:2005.11802v1, Eqs. (3)–(7) and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ParityBell20

open Real

/-- The four-angle expression in Eq. (3). -/
def score (E : ℝ → ℝ) (a b shift : ℝ) : ℝ :=
  E a + E b + E (a-shift) - E (b-shift)

/-- At the four quarter-circle settings an even antipodal correlation
gives exactly four times its quarter-turn value. -/
theorem quarter_score (E : ℝ → ℝ) (he : ∀ θ, E (-θ) = E θ) (ha : ∀ θ, E (π-θ) = -E θ) :
    score E (π/4) (-(π/4)) (π/2) = 4 * E (π/4) := by
  unfold score
  rw [show π/4-π/2 = -(π/4) by ring,
      show -(π/4)-π/2 = -(π-(π/4)) by ring, he, he, ha]
  ring

/-- The negative cosine correlator reaches magnitude two square roots of two. -/
theorem cosine_score :
    |score (fun θ => -cos θ) (π/4) (-(π/4)) (π/2)| = 2 * sqrt 2 := by
  rw [quarter_score _ (fun θ => by rw [cos_neg]) (fun θ => by rw [cos_pi_sub, neg_neg]),
    cos_pi_div_four, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_neg, abs_of_nonneg (by positivity)]
  ring

/-- The example takes a signed real power of the cosine. -/
noncomputable def powerCorrelation (r θ : ℝ) : ℝ :=
  if 0 ≤ cos θ then -((cos θ) ^ r) else (-cos θ) ^ r

/-- Positive powers preserve the evenness and the reflection parity
of the example, including at zeros. -/
theorem power_symmetries (r : ℝ) (hr : 0 < r) :
    (∀ θ, powerCorrelation r (-θ) = powerCorrelation r θ) ∧
    (∀ θ, powerCorrelation r (π-θ) = -powerCorrelation r θ) := by
  constructor
  · intro θ
    simp [powerCorrelation,cos_neg]
  · intro θ
    unfold powerCorrelation
    rw [cos_pi_sub]
    rcases lt_trichotomy (cos θ) 0 with h | h | h
    · simp [neg_nonneg.mpr h.le, not_le_of_gt h]
    · simp [h,Real.zero_rpow hr.ne']
    · simp [h.le,not_le_of_gt (neg_neg_of_pos h)]

/-- The cube-root example gives a strictly larger mathematical score
at the same settings. -/
theorem cube_root_score_gt :
    2 * sqrt 2 < |score (powerCorrelation (1/3)) (π/4) (-(π/4)) (π/2)| := by
  have hr : (0 : ℝ) < 1/3 := by norm_num
  have hs := power_symmetries (1/3) hr
  rw [quarter_score _ hs.1 hs.2]
  have h₀ : 0 < sqrt 2 / 2 := by positivity
  have h₁ : sqrt 2 / 2 < 1 := by
    have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [sqrt_nonneg (2:ℝ)]
  have hp : sqrt 2 / 2 < (sqrt 2 / 2) ^ (1/3 : ℝ) := by
    simpa only [rpow_one] using
      rpow_lt_rpow_of_exponent_gt h₀ h₁ (by norm_num : (1/3:ℝ) < 1)
  unfold powerCorrelation
  rw [cos_pi_div_four]
  simp only [ite_eq_left h₀.le, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    abs_of_nonneg (rpow_nonneg h₀.le _)]
  linarith

end QatlibQuantumEntanglement.Papers.ParityBell20
