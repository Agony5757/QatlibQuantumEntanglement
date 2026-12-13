module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic two- and three-setting slice extensions

The local sign slices in arXiv:0810.1169v1, Eqs. (12)–(15).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FewSetting08

/-- Sign for a deterministic response. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- Two-setting extension of two local Bell expressions. -/
noncomputable def twoValue (a b : ℝ) (plus minus : ℝ) : ℝ :=
  ((a + b) / 2) * plus + ((a - b) / 2) * minus

/-- The deterministic extension is bounded in absolute value exactly
when both component expressions obey their local bounds. -/
theorem two_local_iff (plus minus : ℝ) :
    (∀ a b : Bool, |twoValue (sign a) (sign b) plus minus| ≤ 1) ↔
      |plus| ≤ 1 ∧ |minus| ≤ 1 := by
  constructor
  · intro h
    exact ⟨by simpa [twoValue, sign] using h false false,
      by simpa [twoValue, sign] using h false true⟩
  · rintro ⟨hp, hm⟩ a b
    cases a <;> cases b <;> norm_num [twoValue, sign, hp, hm]

/-- The three-setting extension from the three specified positive-first slices. -/
noncomputable def threeValue (a b c : ℝ) (i₀ i₂ i₃ : ℝ) : ℝ :=
  ((b + c) / 2) * i₀ + ((a - b) / 2) * i₂ + ((a - c) / 2) * i₃

/-- Expansion of Eq. (14) in the three normalized slices of Eq. (15). -/
theorem threeValue_eq (a b c f g h : ℝ) :
    threeValue a b c (f + g + h) (f - g + h) (f + g - h) = a * f + b * g + c * h := by
  unfold threeValue
  ring

/-- The fourth positive-first slice equals the indicated combination,
so it contributes a separate local constraint. -/
theorem remaining_slice (i₀ i₂ i₃ : ℝ) :
    threeValue 1 (-1) (-1) i₀ i₂ i₃ = -i₀ + i₂ + i₃ := by
  norm_num [threeValue]

/-- The three-setting extension is locally valid exactly when the
three supplied slices and the remaining slice obey their bounds. -/
theorem three_local_iff (i₀ i₂ i₃ : ℝ) :
    (∀ a b c : Bool, |threeValue (sign a) (sign b) (sign c) i₀ i₂ i₃| ≤ 1) ↔
      |i₀| ≤ 1 ∧ |i₂| ≤ 1 ∧ |i₃| ≤ 1 ∧ |-i₀ + i₂ + i₃| ≤ 1 := by
  constructor
  · intro h
    exact ⟨by simpa [threeValue, sign] using h false false false,
      by simpa [threeValue, sign] using h false true false,
      by simpa [threeValue, sign] using h false false true,
      by simpa [sign, remaining_slice] using h false true true⟩
  · rintro ⟨h₀, h₂, h₃, h₁⟩ a b c
    cases a <;> cases b <;> cases c <;>
      norm_num [threeValue, sign] at * <;>
      apply abs_le.mpr <;> have ha := abs_le.mp h₀ <;> have hb := abs_le.mp h₂ <;>
      have hc := abs_le.mp h₃ <;> have hd := abs_le.mp h₁ <;> constructor <;> linarith

end QatlibQuantumEntanglement.Papers.FewSetting08
