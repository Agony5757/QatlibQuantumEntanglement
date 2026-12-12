module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The scalar Peres–Horodecki quadratic criterion

Chen and Hu, arXiv:0705.2271v2, Eqs. (4) and (7)–(9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhBell07

open QatlibQuantumEntanglement.Concepts.Separability.XBlocks

/-- The exact quadratic nonnegativity criterion, including the
degenerate leading coefficient. -/
theorem quadratic_nonneg_iff (a b c : ℝ) :
    (∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) ↔
      0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ 4 * a * c := by
  constructor
  · intro h
    have hc : 0 ≤ c := by simpa using h 0
    have ha : 0 ≤ a := by
      by_contra! hn
      let t := (|b| + c + 1) / (-a) + 1
      have hbase : 0 ≤ (|b| + c + 1) / (-a) :=
        div_nonneg (by positivity) (neg_nonneg.mpr hn.le)
      have ht1 : 1 ≤ t := by dsimp [t]; linarith
      have ht : 0 ≤ t := le_trans (by norm_num) ht1
      have hlin : a * t = -(|b| + c + 1) + a := by
        dsimp [t]
        field_simp [hn.ne]
      have hsum : a * t + b ≤ -c - 1 := by linarith [le_abs_self b]
      have hmul := mul_le_mul_of_nonneg_right hsum ht
      have hlarge := mul_le_mul_of_nonpos_left ht1 (show -c - 1 ≤ 0 by linarith)
      have hneg : (a * t + b) * t ≤ -c - 1 := by linarith
      nlinarith [h t]
    refine ⟨ha, hc, ?_⟩
    by_cases ha0 : a = 0
    · subst a
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hh := h (-(c + 1) / b)
        have hm : b * (-(c + 1) / b) = -(c + 1) := by field_simp
        nlinarith
    · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hm := mul_nonneg (show 0 ≤ 4 * a by positivity) (h (-b / (2 * a)))
      have hf : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
          4 * a * c - b ^ 2 := by field_simp; ring
      rw [hf] at hm
      linarith
  · rintro ⟨ha, hc, hdisc⟩ t
    by_cases ha0 : a = 0
    · subst a
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      simpa [hb0] using hc
    have hp : 0 < 4 * a := by positivity
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith [sq_nonneg (2 * a * t + b)]

/-- With visible diagonal coefficients, the discriminant of the paper's
Schmidt expectation is the exact quadratic witness criterion. -/
theorem coefficient_quadratic_nonneg_iff (Y₁ Y₂ Y₃ : ℝ) :
    (∀ t : ℝ, 0 ≤ (Y₂ + Y₃) * t ^ 2 + 2 * Y₁ * t + (Y₃ - Y₂)) ↔
      0 ≤ Y₂ + Y₃ ∧ 0 ≤ Y₃ - Y₂ ∧ Y₁ ^ 2 + Y₂ ^ 2 ≤ Y₃ ^ 2 := by
  rw [quadratic_nonneg_iff]
  constructor <;> rintro ⟨ha, hc, hd⟩ <;> exact ⟨ha, hc, by nlinarith⟩

/-- A strictly positive quadratic refutes the greater-or-equal
discriminant sign in the prose following Eq. (8). -/
theorem printedDiscriminant_counterexample :
    (∀ t : ℝ, 0 ≤ 1 * t ^ 2 + 0 * t + 1) ∧ ¬ (0 : ℝ) ^ 2 - 4 * 1 * 1 ≥ 0 := by
  exact ⟨fun t => by nlinarith [sq_nonneg t], by norm_num⟩

end QatlibQuantumEntanglement.Papers.PhBell07
