module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Maximally entangled mixed X states and the entropy-transport correction

ArXiv:1210.7278v2, Eqs. (7)–(20). The branch formulas are proved for real `n>1`.
Equation (9) misses cross terms between distinct X blocks; the repaired identity and the
surviving entropy nondecrease are separate results.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MaxGme13

/-- Diagonal value shared by the two outer entries of the X-MEMS branch. -/
noncomputable def memsF (n g : ℝ) : ℝ := if g ≤ 1 / (n + 1) then 1 / (n + 1) else g

/-- Diagonal value shared by the remaining `n-1` entries. -/
noncomputable def memsG (n g : ℝ) : ℝ := if g ≤ 1 / (n + 1) then 1 / (n + 1) else (1 - 2 * g) / (n - 1)

/-- Purity of the piecewise X-MEMS matrix. -/
noncomputable def memsPurity (n g : ℝ) : ℝ :=
  2 * memsF n g ^ 2 + (n - 1) * memsG n g ^ 2 + 2 * g ^ 2

/-- Linear entropy with dimension `2*n`. -/
noncomputable def memsEntropy (n g : ℝ) : ℝ :=
  (2 * n) / (2 * n - 1) * (1 - memsPurity n g)

/-- Critical entropy in terms of the number `n` of X blocks. -/
noncomputable def critical (n : ℝ) : ℝ := 2 * n ^ 2 / ((2 * n - 1) * (n + 1))

/-- Critical entropy in terms of the qubit count `N`. -/
noncomputable def criticalN (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * N - 1) / (((2 : ℝ) ^ N - 1) * ((2 : ℝ) ^ (N - 1) + 1))

/-- Trace of the two outer and `n-1` inner diagonal entries. -/
theorem memsTrace {n g : ℝ} (hn : 1 < n) (_hg : 0 ≤ g) (_hg2 : g ≤ 1 / 2) :
    2 * memsF n g + (n - 1) * memsG n g = 1 := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n + 1 ≠ 0 := by linarith
  by_cases h : g ≤ 1 / (n + 1)
  · rw [memsF, memsG, ite_eq_left h, ite_eq_left h]
    field_simp
    ring
  · rw [memsF, memsG, ite_eq_right h, ite_eq_right h]
    field_simp [hn1]
    ring

/-- Both branch-dependent diagonal values are nonnegative. -/
theorem memsF_nonneg {n g : ℝ} (hn : 1 < n) (hg : 0 ≤ g) : 0 ≤ memsF n g := by
  by_cases h : g ≤ 1 / (n + 1)
  · rw [memsF, ite_eq_left h]
    positivity
  · rw [memsF, ite_eq_right h]
    exact hg

/-- The inner diagonal values are nonnegative throughout the physical interval. -/
theorem memsG_nonneg {n g : ℝ} (hn : 1 < n) (_hg : 0 ≤ g) (hg2 : g ≤ 1 / 2) :
    0 ≤ memsG n g := by
  by_cases h : g ≤ 1 / (n + 1)
  · rw [memsG, ite_eq_left h]
    positivity
  · rw [memsG, ite_eq_right h]
    exact div_nonneg (by linarith) (by linarith)

/-- Equation (19), including both branch cases. -/
theorem memsEntropy_formula {n g : ℝ} (hn : 1 < n) (hg : 0 ≤ g) (hg2 : g ≤ 1 / 2) :
    memsEntropy n g = (2 * n) / (2 * n - 1) *
      ((-2 * (n + 1) / (n - 1)) * memsF n g ^ 2 +
        (4 / (n - 1)) * memsF n g + (1 - 1 / (n - 1) - 2 * g ^ 2)) := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n + 1 ≠ 0 := by linarith
  have htr := memsTrace hn hg hg2
  by_cases h : g ≤ 1 / (n + 1)
  · rw [memsEntropy, memsPurity, memsF, memsG, ite_eq_left h, ite_eq_left h]
    field_simp [hn1]
    ring
  · rw [memsEntropy, memsPurity, memsF, memsG, ite_eq_right h, ite_eq_right h]
    field_simp [hn1]
    ring

/-- At zero concurrence the diagonal is uniform over `n+1` entries. -/
theorem critical_eq_entropy_zero {n : ℝ} (hn : 1 < n) :
    memsEntropy n 0 = critical n := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n + 1 ≠ 0 := by linarith
  have h : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rw [memsEntropy, memsPurity, memsF, memsG, ite_eq_left h, ite_eq_left h, critical]
  norm_num
  field_simp [hn1, hn2]
  ring

/-- The qubit-count expression agrees with the block-count expression. -/
theorem criticalN_succ (k : ℕ) : criticalN (k + 1) = critical ((2 : ℝ) ^ k) := by
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk : k + 1 - 1 = k := by omega
  rw [criticalN, critical, h2k, hk, pow_succ, pow_mul]
  have hpow : (4 : ℝ) ^ k = 2 ^ (k * 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm k 2]
  ring_nf
  simp [hpow]

/-- The two-qubit endpoint is the Munro value `8/9`. -/
theorem criticalN_two : criticalN 2 = 8 / 9 := by
  norm_num [criticalN]

/-- Critical entropy is strictly below one above the trivial block count. -/
theorem critical_lt_one {n : ℝ} (hn : 1 < n) : critical n < 1 := by
  have hden : 0 < (2 * n - 1) * (n + 1) := mul_pos (by linarith) (by linarith)
  rw [critical, div_lt_one hden]
  nlinarith

/-- Critical entropy increases for the physical block counts `n>=2`. -/
theorem critical_strictMono {n : ℝ} (hn : 2 ≤ n) : critical n < critical (n + 1) := by
  have h1 : 0 < 2 * n - 1 := by linarith
  have h2 : 0 < n + 1 := by linarith
  have h3 : 0 < 2 * (n + 1) - 1 := by linarith
  have h4 : 0 < n + 2 := by linarith
  rw [critical, critical, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (n - 1)]

/-- Original purity of three X blocks, with `z1` in the distinguished block. -/
noncomputable def originalPurity3 (a1 b1 a2 b2 a3 b3 z1 z2 z3 : ℝ) : ℝ :=
  a1 ^ 2 + b1 ^ 2 + 2 * z1 ^ 2 + a2 ^ 2 + b2 ^ 2 + 2 * z2 ^ 2 +
    a3 ^ 2 + b3 ^ 2 + 2 * z3 ^ 2

/-- Purity after moving the lower diagonal entries into the upper ones. -/
noncomputable def transportedPurity3 (a1 b1 a2 b2 a3 b3 zbar : ℝ) : ℝ :=
  a1 ^ 2 + b1 ^ 2 + 2 * zbar ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2

/-- The sum printed inside Eq. (9), with `r_i=sqrt(a_i*b_i)`. -/
noncomputable def printedEq9Sum (z1 z2 z3 r1 r2 : ℝ) : ℝ :=
  (z2 ^ 2 + 2 * r1 * (z1 - r1 - r2)) + (z3 ^ 2 + 2 * r2 * (z1 - r2 - r1))

/-- Repaired purity identity: Eq. (9) needs twice its printed sum and the cross term. -/
theorem transport_purity_repair (a1 b1 a2 b2 a3 b3 z1 z2 z3 r1 r2 : ℝ)
    (hr1 : r1 ^ 2 = a2 * b2) (hr2 : r2 ^ 2 = a3 * b3) :
    originalPurity3 a1 b1 a2 b2 a3 b3 z1 z2 z3 -
      transportedPurity3 a1 b1 a2 b2 a3 b3 (z1 - r1 - r2) =
        2 * printedEq9Sum z1 z2 z3 r1 r2 + 4 * r1 * r2 := by
  simp [originalPurity3, transportedPurity3, printedEq9Sum]
  ring_nf
  rw [← hr1, ← hr2]
  ring

/-- The printed Eq. (9) sum is nonnegative on the stated concurrence branch. -/
theorem printedEq9Sum_nonneg {z1 z2 z3 r1 r2 : ℝ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hz : r1 + r2 ≤ z1) :
    0 ≤ printedEq9Sum z1 z2 z3 r1 r2 := by
  have h1 : 0 ≤ r1 * (z1 - r1 - r2) := mul_nonneg hr1 (by linarith)
  have h2 : 0 ≤ r2 * (z1 - r1 - r2) := mul_nonneg hr2 (by linarith)
  simp [printedEq9Sum]
  nlinarith [sq_nonneg z2, sq_nonneg z3]

/-- The corrected transformation still cannot decrease linear entropy. -/
theorem transport_purity_nonneg (a1 b1 a2 b2 a3 b3 z1 z2 z3 r1 r2 : ℝ)
    (hr1sq : r1 ^ 2 = a2 * b2) (hr2sq : r2 ^ 2 = a3 * b3)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hz : r1 + r2 ≤ z1) :
    0 ≤ originalPurity3 a1 b1 a2 b2 a3 b3 z1 z2 z3 -
      transportedPurity3 a1 b1 a2 b2 a3 b3 (z1 - r1 - r2) := by
  rw [transport_purity_repair a1 b1 a2 b2 a3 b3 z1 z2 z3 r1 r2 hr1sq hr2sq]
  have hp := printedEq9Sum_nonneg (z1 := z1) (z2 := z2) (z3 := z3) hr1 hr2 hz
  positivity

/-- Two positive roots give a strict counterexample to the printed equality. -/
theorem printed_eq9_missing_cross (a1 b1 a2 b2 a3 b3 z1 z2 z3 r1 r2 : ℝ)
    (hr1sq : r1 ^ 2 = a2 * b2) (hr2sq : r2 ^ 2 = a3 * b3)
    (hr1 : 0 < r1) (hr2 : 0 < r2) :
    originalPurity3 a1 b1 a2 b2 a3 b3 z1 z2 z3 -
      transportedPurity3 a1 b1 a2 b2 a3 b3 (z1 - r1 - r2) >
        2 * printedEq9Sum z1 z2 z3 r1 r2 := by
  rw [transport_purity_repair a1 b1 a2 b2 a3 b3 z1 z2 z3 r1 r2 hr1sq hr2sq]
  nlinarith [mul_pos hr1 hr2]

end QatlibQuantumEntanglement.Papers.MaxGme13
