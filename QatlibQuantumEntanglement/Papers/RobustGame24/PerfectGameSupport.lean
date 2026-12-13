module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Perfect finite game values and supported losing outcomes

ArXiv:2411.03259v1, §2, finite game score and perfect strategy definitions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RobustGame24

variable {Q A : Type*} [Fintype Q] [Fintype A]

/-- The finite game score obtained by summing the accepted outcome mass. -/
noncomputable def winValue (μ : Q → ℝ) (p : Q → A → ℝ) (accept : Q → A → Bool) : ℝ :=
  ∑ q, μ q * ∑ a, if accept q a then p q a else 0

/-- The complementary score given to the losing outcomes in each question. -/
noncomputable def lossValue (μ : Q → ℝ) (p : Q → A → ℝ) (accept : Q → A → Bool) : ℝ :=
  ∑ q, μ q * ∑ a, if accept q a then 0 else p q a

/-- The normalized joint question and answer distribution has total score
one when the two complementary scores are added. -/
theorem score_partition (μ : Q → ℝ) (p : Q → A → ℝ) (accept : Q → A → Bool)
    (hμ : ∑ q, μ q = 1) (hp : ∀ q, ∑ a, p q a = 1) :
    winValue μ p accept + lossValue μ p accept = 1 := by
  unfold winValue lossValue
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ q, μ q * (∑ a, p q a) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      cases accept q a <;> simp
    _ = 1 := by simp [hp, hμ]

/-- A normalized strategy is perfect precisely when every losing
answer at every positive-weight question has zero mass. -/
theorem perfect_iff_zero_losing (μ : Q → ℝ) (p : Q → A → ℝ) (accept : Q → A → Bool)
    (hμ : ∑ q, μ q = 1) (hp : ∀ q, ∑ a, p q a = 1)
    (hm : ∀ q, 0 ≤ μ q) (hn : ∀ q a, 0 ≤ p q a) :
    winValue μ p accept = 1 ↔
      ∀ q a, 0 < μ q → accept q a = false → p q a = 0 := by
  have total := score_partition μ p accept hμ hp
  have hs (q : Q) (a : A) : 0 ≤ (if accept q a then 0 else p q a) := by
    cases accept q a <;> simp [hn]
  have hmass (q : Q) : 0 ≤ μ q * ∑ a, if accept q a then 0 else p q a :=
    mul_nonneg (hm q) (Finset.sum_nonneg fun a _ => hs q a)
  constructor
  · intro h q a hq ha
    have hz : lossValue μ p accept = 0 := by linarith
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hmass q)).mp hz q (Finset.mem_univ q)
    have hinner := (mul_eq_zero.mp hprod).resolve_left hq.ne'
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hs q a)).mp hinner a (Finset.mem_univ a)
    simpa [ha] using hterm
  · intro h
    have hz : lossValue μ p accept = 0 := by
      unfold lossValue
      apply Finset.sum_eq_zero
      intro q _
      rcases (hm q).eq_or_lt with hq | hq
      · simp [← hq]
      · suffices (∑ a, if accept q a then 0 else p q a) = 0 by rw [this, mul_zero]
        apply Finset.sum_eq_zero
        intro a _
        cases ha : accept q a
        · simp [h q a hq ha]
        · simp
    linarith

end QatlibQuantumEntanglement.Papers.RobustGame24
