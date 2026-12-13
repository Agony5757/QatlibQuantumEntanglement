module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conditional assemblage fidelity with finite outcome weights

ArXiv:2002.02823v3, Eqs. (1)–(2). For pure target components
the overlap parameter is the squared transition amplitude.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SteerSelf20

/-- The single-setting fidelity expression with the squared overlap factored in. -/
noncomputable def settingFidelity {O : Type*} [Fintype O] (p q overlap : O → ℝ) : ℝ :=
  ∑ a, Real.sqrt (p a * q a * overlap a)

/-- For normalized outcome weights and overlaps in the unit interval the
fidelity at any given setting is at most one. -/
theorem settingFidelity_le {O : Type*} [Fintype O] (p q overlap : O → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (ho : ∀ a, overlap a ≤ 1) (hnp : ∑ a, p a = 1) (hnq : ∑ a, q a = 1) :
    settingFidelity p q overlap ≤ 1 := by
  unfold settingFidelity
  calc
    (∑ a, Real.sqrt (p a * q a * overlap a)) ≤ ∑ a, (p a + q a) / 2 := by
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ Real.sqrt (p a * q a) := Real.sqrt_le_sqrt (by
          simpa using mul_le_mul_of_nonneg_left (ho a) (mul_nonneg (hp a) (hq a)))
        _ ≤ _ := by
          have h : p a * q a ≤ ((p a + q a) / 2) ^ 2 := by
            nlinarith only [sq_nonneg (p a - q a)]
          apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (add_nonneg (hp a) (hq a)) (by norm_num))).mp
          rwa [Real.sq_sqrt (mul_nonneg (hp a) (hq a))]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hnp, hnq]; norm_num

/-- Identical outcome weights and certain overlaps give fidelity one. -/
theorem settingFidelity_self {O : Type*} [Fintype O] (p : O → ℝ)
    (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) :
    settingFidelity p p (fun _ => 1) = 1 := by
  simpa [settingFidelity, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg, hp] using h

/-- The uniform average over a nonempty finite setting family is bounded. -/
theorem meanFidelity_le {X O : Type*} [Fintype X] [Nonempty X] [Fintype O]
    (p q overlap : X → O → ℝ)
    (hp : ∀ x a, 0 ≤ p x a) (hq : ∀ x a, 0 ≤ q x a)
    (ho : ∀ x a, overlap x a ≤ 1) (hnp : ∀ x, ∑ a, p x a = 1) (hnq : ∀ x, ∑ a, q x a = 1) :
    (∑ x, settingFidelity (p x) (q x) (overlap x)) / Fintype.card X ≤ 1 := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hx).mpr
  simpa using (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    settingFidelity_le (p x) (q x) (overlap x) (hp x) (hq x) (ho x) (hnp x) (hnq x))

end QatlibQuantumEntanglement.Papers.SteerSelf20
