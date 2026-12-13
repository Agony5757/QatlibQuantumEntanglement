module

public import QatlibQuantumEntanglement.Papers.BellAssump24.FactorizedCorrelators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A finite joint-output channel with two Bell marginals

Plávala, arXiv:1707.08650v2, §§IV and VIII, in the finite
classical-output restriction with common joint marginal.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChannelCompat17

open QatlibQuantumEntanglement.Papers.BellAssump24

/-- A compatible binary output supplies both of Bob's answers. -/
abbrev JointOutcome := Bool × Bool

/-- Select the marginal output associated with Bob's setting. -/
def select (q : JointOutcome) (y : Bool) : Bool := if y then q.2 else q.1

/-- The joint probability for Alice and the selected output of Bob's
compatible channel. -/
def marginal (p : Bool → Bool → JointOutcome → ℝ) (x y a b : Bool) : ℝ :=
  ∑ q, if select q y = b then p x a q else 0

/-- Summing over Alice's outcomes recovers the same selected marginal
of the common output, for either choice of Alice's setting. -/
theorem selected_bob_marginal (p : Bool → Bool → JointOutcome → ℝ) (w : JointOutcome → ℝ)
    (hm : ∀ x q, p x false q + p x true q = w q) (x y b : Bool) :
    marginal p x y false b + marginal p x y true b =
      ∑ q, if select q y = b then w q else 0 := by
  unfold marginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : select q y = b <;> simp [h,hm x q]

/-- The signed marginal correlation constructed by reading a joint output. -/
def corr (p : Bool → Bool → JointOutcome → ℝ) (x y : Bool) : ℝ :=
  ∑ q, (p x false q - p x true q) * (if select q y then -1 else 1)

/-- A common normalized joint-output distribution and nonnegative
joint probabilities yield a bounded local CHSH correlation. -/
theorem joint_output_chsh (p : Bool → Bool → JointOutcome → ℝ) (w : JointOutcome → ℝ)
    (hp : ∀ x a q, 0 ≤ p x a q) (hn : ∑ q, w q = 1)
    (hm : ∀ x q, p x false q + p x true q = w q) :
    |value (corr p)| ≤ 2 := by
  have hw (q : JointOutcome) : 0 ≤ w q := by
    rw [← hm false q]
    exact add_nonneg (hp _ _ _) (hp _ _ _)
  let A : JointOutcome → Bool → ℝ := fun q x => (p x false q - p x true q) / w q
  let B : JointOutcome → Bool → ℝ := fun q y => if select q y then -1 else 1
  have hA (q : JointOutcome) (x : Bool) : |A q x| ≤ 1 := by
    by_cases hz : w q = 0
    · simp [A,hz]
    · have hpos := lt_of_le_of_ne (hw q) (Ne.symm hz)
      dsimp [A]
      rw [abs_div, abs_of_nonneg (hw q), div_le_iff₀ hpos, one_mul, abs_le]
      constructor <;> linarith [hp x false q, hp x true q, hm x q]
  have hB (q : JointOutcome) (y : Bool) : |B q y| ≤ 1 := by
    unfold B
    split <;> norm_num
  have hc : corr p = correlation w A B := by
    funext x y
    unfold corr correlation
    apply Finset.sum_congr rfl
    intro q _
    have he : w q * A q x = p x false q - p x true q := by
      by_cases hz : w q = 0
      · have hf := hp x false q
        have ht := hp x true q
        have hm' := hm x q
        rw [hz] at hm'
        rw [hz, zero_mul]
        linarith
      · unfold A
        rw [mul_div_cancel₀ _ hz]
    rw [← mul_assoc,he]
  rw [hc]
  exact factorized_abs_le w A B hw hn hA hB

end QatlibQuantumEntanglement.Papers.ChannelCompat17
