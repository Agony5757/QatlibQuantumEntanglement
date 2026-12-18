module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite hashing accounting and Bell-error support

ArXiv:2503.00445v1, Fig. 3 and Methods §IV.A–B.
Entropy optimization and the operational fidelity bound are tracked separately.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NeutralDist25

/-- After r measured rounds the protocol has n−r unmeasured pairs. -/
def remainingPairs (n r : ℕ) : ℕ := n - r

theorem remainingPairs_add {n r : ℕ} (h : r ≤ n) : remainingPairs n r + r = n := by
  exact Nat.sub_add_cancel h

/-- The finite rate in the convention m/n. -/
noncomputable def finiteRate (n r : ℕ) : ℝ := (remainingPairs n r : ℝ) / n

theorem finiteRate_nonneg (n r : ℕ) : 0 ≤ finiteRate n r := by
  unfold finiteRate
  positivity

theorem finiteRate_zero_rounds {n : ℕ} (hn : 0 < n) : finiteRate n 0 = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [finiteRate, remainingPairs, hnR]

/-- The Hartley support of a finite Bell spectrum. -/
noncomputable def spectrumSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι → ℝ) : Finset ι := Finset.univ.filter fun i => weight i ≠ 0

theorem mem_spectrumSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {weight : ι → ℝ} {i : ι} : i ∈ spectrumSupport weight ↔ weight i ≠ 0 := by
  simp [spectrumSupport]

/-- Outside the Hartley support the spectrum contributes exactly zero. -/
theorem sum_eq_sum_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weight : ι → ℝ) : (∑ i, weight i) = ∑ i ∈ spectrumSupport weight, weight i := by
  symm
  apply Finset.sum_subset
  · exact Finset.filter_subset _ _
  · intro i _ hi
    simp only [spectrumSupport, Finset.mem_filter, not_and, Classical.not_not] at hi
    exact hi (Finset.mem_univ i)

/-- Eq. (11): number of Pauli strings of Hamming weight w. -/
def pauliWeightCount (n w : ℕ) : ℕ := Nat.choose n w * 3 ^ w

theorem pauliWeightCount_zero (n : ℕ) : pauliWeightCount n 0 = 1 := by
  simp [pauliWeightCount]

theorem pauliWeightCount_one (n : ℕ) : pauliWeightCount n 1 = 3 * n := by
  simp [pauliWeightCount, Nat.choose_one_right, Nat.mul_comm]

/-- Cumulative count of errors with weight at most w. -/
def pauliCumulativeCount (n w : ℕ) : ℕ := ∑ i ∈ Finset.range (w + 1), pauliWeightCount n i

theorem pauliCumulativeCount_zero (n : ℕ) : pauliCumulativeCount n 0 = 1 := by
  simp [pauliCumulativeCount, pauliWeightCount]

end QatlibQuantumEntanglement.Papers.NeutralDist25
