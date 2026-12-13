module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concatenation of biased binary channels

The finite correlation composition and disconnected limit of
arXiv:1507.07514v3, Theorem 1.1(1).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Disconnect15

open Filter
open scoped Topology

/-- A binary symmetric channel with signed correlation c. -/
noncomputable def channel (c : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + c) / 2 else (1 - c) / 2

/-- Each binary output row is normalized and pointwise nonnegative
for physical correlation in the interval [−1,1]. -/
theorem channel_probability (c : ℝ) (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (x : Bool) :
    (∀ y, 0 ≤ channel c x y) ∧ (∑ y, channel c x y) = 1 := by
  constructor
  · intro y
    unfold channel
    split <;> linarith
  · cases x <;> simp [channel] <;> ring

/-- Composition of the two binary channels multiplies their signed correlations. -/
theorem channel_comp (c d : ℝ) (x z : Bool) :
    (∑ y, channel c x y * channel d y z) = channel (c * d) x z := by
  cases x <;> cases z <;> simp [channel] <;> ring

/-- The n-step channel, including the identity at zero steps. -/
noncomputable def iterate (c : ℝ) : ℕ → Bool → Bool → ℝ
  | 0, x, z => if x = z then 1 else 0
  | n + 1, x, z => ∑ y, iterate c n x y * channel c y z

/-- The nth-step correlation is the nth power, with the source's
correctness probability obtained by taking the diagonal entries. -/
theorem iterate_eq_channel (c : ℝ) (n : ℕ) (x z : Bool) :
    iterate c n x z = channel (c ^ n) x z := by
  induction n generalizing x z with
  | zero =>
    simp [iterate, channel]
  | succ n ih =>
    simp only [iterate, ih, channel_comp, pow_succ]

/-- A signed Bernoulli input with parameter θ, encoded as a Boolean. -/
noncomputable def inputProbability (θ : ℝ) (x : Bool) : ℝ :=
  if x then (1 + θ) / 2 else (1 - θ) / 2

/-- The probability of output one after n concatenated channel steps
is the affine Bernoulli law of Theorem 1.1(1). -/
theorem output_one (c θ : ℝ) (n : ℕ) :
    (∑ x, inputProbability θ x * iterate c n x true) = (1 + c ^ n * θ) / 2 := by
  simp [inputProbability, iterate_eq_channel, channel]
  ring

/-- With correlation strictly less than one in absolute value, both
output probabilities converge to one half independently of the input. -/
theorem tendsto_disconnected (c : ℝ) (hc : |c| < 1) (x z : Bool) :
    Tendsto (fun n => iterate c n x z) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc
  simp_rw [iterate_eq_channel, channel]
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  by_cases hx : x = z
  · simpa [hx] using (h1.add h).div_const 2
  · simpa [hx] using (h1.sub h).div_const 2

end QatlibQuantumEntanglement.Papers.Disconnect15
