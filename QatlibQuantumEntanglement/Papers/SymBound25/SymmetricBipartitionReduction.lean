module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Symmetric subspace dimensions and bipartition reduction for N-qubit Dicke states

ArXiv:2510.23480v1, §II B Eq. (1) and §III A: the symmetric subspace of `N` qubits has dimension
`N + 1`, bipartitions reduce to cardinality cuts `k | (N - k)` with local symmetric dimensions
`(k + 1) × (N - k + 1)`, so `N = 2` and `N = 3` only yield `2 × 2` and `3 × 2` cuts (where PPT
implies separability) while `N = 4` is the smallest qubit count admitting a `3 × 3` symmetric cut.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymBound25

/-- Dimension `N + 1` of the `N`-qubit symmetric subspace spanned by Dicke states `|D_N^α⟩`
for `α = 0, …, N`. -/
def symDim (N : ℕ) : ℕ := N + 1

/-- The `N`-qubit symmetric subspace contains `N + 1` Dicke states and their binomial
multiplicities sum to `2^N`. -/
theorem dicke_multiplicities_sum (N : ℕ) :
    ∑ α ∈ Finset.range (symDim N), Nat.choose N α = 2 ^ N := by
  simpa [symDim] using Nat.sum_range_choose N

/-- For `N = 2`, every nontrivial bipartition `k | (2 - k)` has `k = 1`, giving local symmetric
dimensions `2 × 2`. -/
theorem n2_only_two_by_two (k : ℕ) (hk0 : 0 < k) (hk2 : k < 2) :
    k = 1 ∧ symDim k = 2 ∧ symDim (2 - k) = 2 := by
  have hk : k = 1 := by omega
  subst hk
  simp [symDim]

/-- For `N = 3`, every nontrivial bipartition `k | (3 - k)` has `{symDim k, symDim (3 - k)}` equal
to `{2, 3}`, so every cut is `2 × 3` or `3 × 2`. -/
theorem n3_only_two_by_three (k : ℕ) (hk0 : 0 < k) (hk3 : k < 3) :
    (symDim k = 2 ∧ symDim (3 - k) = 3) ∨ (symDim k = 3 ∧ symDim (3 - k) = 2) := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl <;> simp [symDim]

/-- Every nontrivial bipartition of `N ≤ 3` qubits has product of symmetric local dimensions at
most `6` (only `2 × 2`, `2 × 3`, or `3 × 2`), matching Peres–Horodecki completeness. -/
theorem n_le_three_ppt_complete (N k : ℕ) (hN : N ≤ 3) (hk0 : 0 < k) (hkN : k < N) :
    symDim k * symDim (N - k) ≤ 6 := by
  simp only [symDim]
  have hcases : (N = 2 ∧ k = 1) ∨ (N = 3 ∧ k = 1) ∨ (N = 3 ∧ k = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- `N = 4` is the smallest qubit number admitting a nontrivial bipartition with local symmetric
dimensions both at least `3` (`2 | 2` gives `3 × 3`, product `9 > 6`). -/
theorem n4_first_beyond_six :
    symDim 2 = 3 ∧ symDim (4 - 2) = 3 ∧ 6 < symDim 2 * symDim (4 - 2) := by
  simp [symDim]

/-- For every `N ≥ 4`, the balanced cut `k = 2` yields symmetric local dimensions `3 × (N - 1)`
with product strictly exceeding `6`. -/
theorem n_ge_four_has_large_cut (N : ℕ) (hN : 4 ≤ N) :
    0 < 2 ∧ 2 < N ∧ 6 < symDim 2 * symDim (N - 2) := by
  simp only [symDim]
  omega

end QatlibQuantumEntanglement.Papers.SymBound25
