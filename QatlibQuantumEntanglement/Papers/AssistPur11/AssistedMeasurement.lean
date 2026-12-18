module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite cost and rate bookkeeping for assisted multiparty protocols

ArXiv:1105.4657v1, Theorem 4.1.2 and Eqs. (5.10)–(5.14).
These scalar identities do not establish the underlying decoupling or measurement existence theorems.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AssistPur11

/-- Logarithmic cost difference for a product of two senders' K and L parameters. -/
noncomputable def pairCost (K1 L1 K2 L2 : ℝ) : ℝ :=
  Real.log (K1 * K2) - Real.log (L1 * L2)

/-- The product cost is the sum of the two individual logarithmic costs. -/
theorem pairCost_eq_sum {K1 L1 K2 L2 : ℝ}
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hL1 : 0 < L1) (hL2 : 0 < L2) :
    pairCost K1 L1 K2 L2 =
      (Real.log K1 - Real.log L1) + (Real.log K2 - Real.log L2) := by
  unfold pairCost
  rw [Real.log_mul (ne_of_gt hK1) (ne_of_gt hK2),
    Real.log_mul (ne_of_gt hL1) (ne_of_gt hL2)]
  ring

/-- The nonnegative form of one subset's cost constraint in Theorem 4.1.2. -/
theorem subset_cost_identity {K L H : ℝ} (hK : 0 < K) (hL : 0 < L) :
    Real.log K - Real.log L + H = Real.log (K / L) + H := by
  rw [Real.log_div (ne_of_gt hK) (ne_of_gt hL)]

/-- The finite double-blocking lower estimate after two small losses. -/
def blockedRate (alpha delta L : ℝ) : ℝ := (1 - alpha) * (L - 2 * delta)

/-- Zero failure probability and zero entropy loss recover the target min-cut rate. -/
theorem blockedRate_perfect (L : ℝ) : blockedRate 0 0 L = L := by
  norm_num [blockedRate]

/-- The blocking estimate is bounded above by L in its nonnegative regime. -/
theorem blockedRate_le {alpha delta L : ℝ}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) (hd : 0 ≤ delta) (hL : 2 * delta ≤ L) :
    blockedRate alpha delta L ≤ L := by
  unfold blockedRate
  have hcoef := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hL) (sub_nonneg.mpr ha1)
  nlinarith [hcoef]

/-- The assisted lower bound includes the unassisted coherent-information term. -/
theorem unassisted_le_assisted_bound (r L : ℝ) : r ≤ max r L := by
  exact le_max_left r L

/-- The assisted lower bound also includes the min-cut coherent-information term. -/
theorem mincut_le_assisted_bound (r L : ℝ) : L ≤ max r L := by
  exact le_max_right r L

/-- The minimum of two coherent informations is bounded by either cut. -/
theorem mincut_le_cuts (left right : ℝ) :
    min left right ≤ left ∧ min left right ≤ right := by
  exact ⟨min_le_left left right, min_le_right left right⟩

end QatlibQuantumEntanglement.Papers.AssistPur11
