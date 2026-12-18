module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell-diagonal storage and Bell-preserving-gate enumeration

ArXiv:2307.06354v1, §III and Table I. The exact finite counts do not
assert the separate n>2 representation or full-stack optimization claims.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FastPurSim23

/-- The 2n-bit diagonal representation of n Bell pairs. -/
def diagonalBits (n : ℕ) : ℕ := 2 * n

theorem diagonalBits_two : diagonalBits 2 = 4 := by
  norm_num [diagonalBits]

theorem diagonalBits_linear (n m : ℕ) :
    diagonalBits (n + m) = diagonalBits n + diagonalBits m := by
  unfold diagonalBits
  ring

/-- The five fixed-length gate indices: g0,h,f,p1,p2. -/
def gateIndexCount : ℕ := 5

theorem gateIndexCount_eq : gateIndexCount = 5 := rfl

/-- The exact B2 enumeration 20×6×6×4×4. -/
def bpTwoCount : ℕ := 20 * 6 * 6 * 4 * 4

theorem bpTwoCount_eq : bpTwoCount = 11520 := by
  norm_num [bpTwoCount]

theorem bpTwoCount_factored :
    20 * 6 * 6 * 4 * 4 = 720 * 16 ∧ 720 * 16 = 11520 := by
  norm_num

/-- Four phase choices per qubit. -/
def pauliPhaseCount (n : ℕ) : ℕ := 4 ^ n

theorem pauliPhaseCount_one : pauliPhaseCount 1 = 4 := by
  norm_num [pauliPhaseCount]

theorem pauliPhaseCount_two : pauliPhaseCount 2 = 16 := by
  norm_num [pauliPhaseCount]

/-- Four Bell labels per pair in the diagonal model. -/
def bellLabelCount (n : ℕ) : ℕ := 4 ^ n

theorem bellLabelCount_two : bellLabelCount 2 = 16 := by
  norm_num [bellLabelCount]

/-- A larger circuit cannot use the special B2 count as its own cardinality. -/
theorem largerCircuit_ne_two {n : ℕ} (h : 2 < n) : n ≠ 2 := by
  linarith

end QatlibQuantumEntanglement.Papers.FastPurSim23
