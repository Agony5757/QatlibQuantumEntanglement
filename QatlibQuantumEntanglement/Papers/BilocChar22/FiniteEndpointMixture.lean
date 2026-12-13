module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The independent deterministic endpoint margins of a finite bilocal model

ArXiv:2210.04207v1, Theorem 2.1, Eqs. (2.9)–(2.11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BilocChar22

/-- The joint weight of the three deterministic response plans after
coarse-graining the two independent finite sources. -/
def planWeight {S T A B C : Type*} [Fintype S] [Fintype T]
    (q : S → ℝ) (r : T → ℝ) (left : S → A → ℝ)
    (mid : S → T → B → ℝ) (right : T → C → ℝ) (a : A) (b : B) (c : C) : ℝ :=
  ∑ s, ∑ t, ((q s * left s a) * (r t * right t c)) * mid s t b

/-- The finite single-source weight of an endpoint response plan. -/
def endpointWeight {S A : Type*} [Fintype S] (q : S → ℝ) (plan : S → A → ℝ) (a : A) : ℝ :=
  ∑ s, q s * plan s a

/-- Eliminating Bob's response plan leaves a product of the two
endpoint weights. This is the finite marginal in Eq. (2.11). -/
theorem endpoint_weights_factor {S T A B C : Type*} [Fintype S] [Fintype T] [Fintype B]
    (q : S → ℝ) (r : T → ℝ) (left : S → A → ℝ)
    (mid : S → T → B → ℝ) (right : T → C → ℝ)
    (h : ∀ s t, ∑ b, mid s t b = 1) (a : A) (c : C) :
    (∑ b, planWeight q r left mid right a b c) =
      endpointWeight q left a * endpointWeight r right c := by
  let weight (s : S) (t : T) (b : B) := ((q s * left s a) * (r t * right t c)) * mid s t b
  change (∑ b, ∑ s, ∑ t, weight s t b) = _
  calc
    _ = ∑ s, ∑ b, ∑ t, weight s t b := Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ b, weight s t b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [weight, ← Finset.mul_sum, h, mul_one, endpointWeight]
      rw [Finset.sum_mul]

/-- For every pair of positive-mass endpoint plans, conditioning the
joint weight on that pair yields a normalized Bob response table. -/
theorem conditional_middle_normalized {S T A B C : Type*} [Fintype S] [Fintype T] [Fintype B]
    (q : S → ℝ) (r : T → ℝ) (left : S → A → ℝ)
    (mid : S → T → B → ℝ) (right : T → C → ℝ)
    (h : ∀ s t, ∑ b, mid s t b = 1) (a : A) (c : C)
    (hm : endpointWeight q left a * endpointWeight r right c ≠ 0) :
    (∑ b, planWeight q r left mid right a b c /
      (endpointWeight q left a * endpointWeight r right c)) = 1 := by
  rw [← Finset.sum_div, endpoint_weights_factor q r left mid right h a c, div_self hm]

end QatlibQuantumEntanglement.Papers.BilocChar22
