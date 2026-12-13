module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Finite factorized local correlations

The bipartite finite hidden-variable specialization of arXiv:1405.7321v1,
§2.3, Eqs. (14)–(15).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LhvEntangled14

variable {X Y A B H : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype H]

/-- The finite form of Eq. (14). -/
def correlation (w : H → ℝ) (p : H → X → A → ℝ) (q : H → Y → B → ℝ)
    (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  ∑ h, w h * (p h x a * q h y b)

/-- The deterministic product vertex of Eq. (15). -/
def vertex [DecidableEq A] [DecidableEq B] (s : X → A) (t : Y → B)
    (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (if s x = a then 1 else 0) * (if t y = b then 1 else 0)

/-- The weight of a joint deterministic response table obtained by sampling
each local setting conditionally and independently. -/
def vertexWeight (w : H → ℝ) (p : H → X → A → ℝ) (q : H → Y → B → ℝ)
    (s : X → A) (t : Y → B) : ℝ :=
  ∑ h, w h * ((∏ x, p h x (s x)) * ∏ y, q h y (t y))

private theorem response_mass {S O : Type*} [Fintype S] [Fintype O] [DecidableEq S]
    (p : S → O → ℝ) (hp : ∀ x, ∑ a, p x a = 1) :
    (∑ s : S → O, ∏ x, p x (s x)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hp]

private theorem response_marginal {S O : Type*} [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O]
    (p : S → O → ℝ) (hp : ∀ x, ∑ a, p x a = 1) (x : S) (a : O) :
    (∑ s : S → O, (∏ z, p z (s z)) * (if s x = a then 1 else 0)) = p x a := by
  classical
  let r (z : S) (b : O) := if z = x then (if b = a then p z b else 0) else p z b
  have ht : ∀ s : S → O, (∏ z, p z (s z)) * (if s x = a then 1 else 0) =
      ∏ z, r z (s z) := by
    intro s
    by_cases hs : s x = a
    · simp only [ite_eq_left hs, mul_one]
      apply Finset.prod_congr rfl
      intro z _
      by_cases hz : z = x
      · subst z
        simp [r, hs]
      · simp [r, hz]
    · rw [ite_eq_right hs, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [r, hs])
  simp_rw [ht]
  rw [← Fintype.prod_sum, Finset.prod_eq_single x]
  · simp [r]
  · intro z _ hz
    simp [r, hz, hp]
  · simp

/-- Normalized local response kernels and shared randomness give normalized
nonnegative weights on the deterministic product vertices. -/
theorem vertexWeight_probability [DecidableEq X] [DecidableEq Y] (w : H → ℝ) (p : H → X → A → ℝ) (q : H → Y → B → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hp : ∀ h x a, 0 ≤ p h x a) (hq : ∀ h y b, 0 ≤ q h y b)
    (ht : ∑ h, w h = 1) (hpa : ∀ h x, ∑ a, p h x a = 1)
    (hqa : ∀ h y, ∑ b, q h y b = 1) :
    (∀ s t, 0 ≤ vertexWeight w p q s t) ∧
      (∑ s, ∑ t, vertexWeight w p q s t) = 1 := by
  constructor
  · intro s t
    exact Finset.sum_nonneg fun h _ => mul_nonneg (hw h)
      (mul_nonneg (Finset.prod_nonneg fun x _ => hp h x (s x))
        (Finset.prod_nonneg fun y _ => hq h y (t y)))
  · let F (s : X → A) (t : Y → B) (h : H) :=
      w h * ((∏ x, p h x (s x)) * ∏ y, q h y (t y))
    change (∑ s, ∑ t, ∑ h, F s t h) = 1
    calc
      (∑ s, ∑ t, ∑ h, F s t h) = ∑ s, ∑ h, ∑ t, F s t h :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h, ∑ s, ∑ t, F s t h := Finset.sum_comm
      _ = ∑ h, w h := by
        apply Finset.sum_congr rfl
        intro h _
        have hsum (s : X → A) : (∑ t, F s t h) = w h * ∏ x, p h x (s x) := by
          dsimp only [F]
          simp only [← mul_assoc, ← Finset.mul_sum, response_mass _ (hqa h), mul_one]
        simp only [hsum, ← Finset.mul_sum, response_mass _ (hpa h), mul_one]
      _ = 1 := ht

/-- Every finite factorized local behavior is the displayed mixture
of deterministic vertices, pointwise on all settings and outcomes. -/
theorem correlation_eq_vertex_mixture [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (w : H → ℝ) (p : H → X → A → ℝ) (q : H → Y → B → ℝ)
    (hp : ∀ h x, ∑ a, p h x a = 1) (hq : ∀ h y, ∑ b, q h y b = 1)
    (x : X) (y : Y) (a : A) (b : B) :
    correlation w p q x y a b =
      ∑ s, ∑ t, vertexWeight w p q s t * vertex s t x y a b := by
  unfold correlation vertexWeight vertex
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (X → A)))
    (t := (Finset.univ : Finset H))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  let P := fun s : X → A => (∏ z, p h z (s z)) * (if s x = a then 1 else 0)
  let Q := fun t : Y → B => (∏ z, q h z (t z)) * (if t y = b then 1 else 0)
  calc
    w h * (p h x a * q h y b) = w h * ((∑ s, P s) * ∑ t, Q t) := by
      rw [response_marginal (p h) (hp h), response_marginal (q h) (hq h)]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      dsimp [P, Q]
      ring

end QatlibQuantumEntanglement.Papers.LhvEntangled14
