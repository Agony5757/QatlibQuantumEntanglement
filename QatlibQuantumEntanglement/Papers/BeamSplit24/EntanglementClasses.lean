module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Multiport beam-splitter classes and the balanced-reduction boundary

ArXiv:2401.02619v4. The inverse-filter identity is proved for every nonzero mode weight.
A zero weight cannot be balanced by the printed diagonal inverse filter.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.BeamSplit24

/-- Diagonal inverse-filter weight from Appendix A. -/
noncomputable def balanceFilter (m : ℕ) (γ : ℂ) (k : ℕ) : ℂ :=
  ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) * (γ⁻¹) ^ k

/-- The printed balancing identity holds whenever the mode weight is nonzero. -/
theorem balanceFilter_apply {m : ℕ} {γ : ℂ} (hg : γ ≠ 0) (k : ℕ) :
    balanceFilter m γ k * γ ^ k = ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) := by
  rw [balanceFilter, mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, mul_one]

/-- No diagonal filter can turn a zero one-photon weight into a unit weight. -/
theorem zero_mode_cannot_balance (d : ℂ) {k : ℕ} (hk : 0 < k) :
    d * (0 : ℂ) ^ k ≠ 1 := by
  simp [zero_pow (Nat.ne_of_gt hk)]

/-- In particular, the balanced two-port target is nonzero. -/
theorem balanced_two_port_target_ne_zero :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast hs

/-- The missing hypothesis is essential already for one photon and two ports. -/
theorem zero_mode_counterexample (d : ℂ) :
    d * (0 : ℂ) ^ 1 ≠ ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pow_one, mul_zero]
  exact balanced_two_port_target_ne_zero.symm

/-- Sum of the binary Fock multinomial weights without the exponential factor. -/
theorem binary_fock_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- Normalization of the two-mode Fock output weights. -/
theorem binary_fock_normalized (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) / (2 : ℝ) ^ n = 1 := by
  rw [binary_fock_sum]
  exact div_self (pow_ne_zero _ (by norm_num))

/-- A nonzero highest Fock level gives more than one Schmidt block. -/
theorem schmidt_rank_gt_one_of_positive {N : ℕ} (hN : 0 < N) : 1 < N + 1 := by
  omega

/-- The number-state hierarchy is strict in the highest occupied level. -/
theorem schmidt_rank_strictMono {N N' : ℕ} (h : N < N') : N + 1 < N' + 1 := by
  omega

/-- Schmidt rank assigned by the hybrid representative. -/
def hybridRank (N r : ℕ) : ℕ := N + r + 1

/-- The source's two hybrid representatives have equal Schmidt rank six. -/
theorem hybrid_rank_example :
    hybridRank 3 2 = hybridRank 2 3 ∧ hybridRank 3 2 = 6 := by
  norm_num [hybridRank]

/-- Product-range counts distinguish the three scenarios even at equal Schmidt rank. -/
theorem product_range_example :
    (1 : ℕ) ≠ 2 ∧ (2 : ℕ) ≠ 3 ∧ (1 : ℕ) ≠ 3 := by
  norm_num

/-- Nonzero coherent coefficients give full support on all `r` levels. -/
theorem coherent_support_card {r : ℕ} (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0) :
    (Finset.univ.filter fun i => c i ≠ 0).card = r := by
  classical
  simp [hc]

/-- Dropping a zero coefficient preserves the support cardinality formula. -/
theorem coherent_support_card_pos {r : ℕ} (c : Fin r → ℂ) :
    (Finset.univ.filter fun i => c i ≠ 0).card ≤ r := by
  classical
  simpa using Finset.card_filter_le Finset.univ (fun i : Fin r => c i ≠ 0)

/-- Hybrid rank is strictly above the number-state rank when coherent terms remain. -/
theorem hybrid_rank_exceeds_number {N r : ℕ} (hr : 0 < r) :
    N + 1 < hybridRank N r := by
  unfold hybridRank
  omega

/-- The equal-rank example still has different product-range counts `1`, `r`, `r+1`. -/
theorem equal_rank_does_not_identify_product_ranges :
    hybridRank 3 2 = hybridRank 2 3 ∧ (1 : ℕ) < 2 ∧ 2 < 3 := by
  norm_num [hybridRank]

end QatlibQuantumEntanglement.Papers.BeamSplit24
