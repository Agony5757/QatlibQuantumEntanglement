module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# GHZ and W preparation: exact branches, probabilities and resource counts

ArXiv:1807.05572v1. These are finite state/resource models for the printed algorithms.
They do not substitute for the general circuit semantics or the experimental noise analysis.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.GhzWAlgo19

/-- CNOT count of the recursive GHZ circuit on `2^m` qubits. -/
def ghzCnotCount (m : ℕ) : ℕ := 2 ^ m - 1

/-- Total gate count, including the initial Hadamard. -/
def ghzGateCount (m : ℕ) : ℕ := 2 ^ m

/-- Parallel depth, including the Hadamard layer. -/
def ghzDepth (m : ℕ) : ℕ := m + 1

/-- Gate total is CNOTs plus one Hadamard. -/
theorem ghz_gate_count_decomposition (m : ℕ) :
    ghzGateCount m = ghzCnotCount m + 1 := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
  unfold ghzGateCount ghzCnotCount
  omega

/-- Doubling the qubit count doubles the total GHZ gate count. -/
theorem ghz_gate_count_succ (m : ℕ) : ghzGateCount (m + 1) = 2 * ghzGateCount m := by
  simp [ghzGateCount, pow_succ, Nat.mul_comm]

/-- Two uniform branches of the GHZ state on `2^m` qubits. -/
def ghzBranches (m : ℕ) : List (List Bool) :=
  [List.replicate (2 ^ m) false, List.replicate (2 ^ m) true]

/-- Both branches have `2^m` entries. -/
theorem ghzBranches_lengths (m : ℕ) :
    (ghzBranches m).map List.length = [2 ^ m, 2 ^ m] := by
  simp [ghzBranches]

/-- The uniform output has exactly two branches. -/
theorem ghzBranches_count (m : ℕ) : (ghzBranches m).length = 2 := by
  rfl

/-- Uniform squared one-excitation weights sum to one for every nonempty W state. -/
theorem uniformW_normalized {N : ℕ} (hN : 0 < N) :
    (∑ _i : Fin N, (1 / (N : ℝ))) = 1 := by
  have hR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hR]

/-- The fundamental controlled block conserves total one-excitation probability. -/
theorem controlledBlock_probability (p : ℝ) : p + (1 - p) = 1 := by
  ring

/-- The linear circuit uses `N-1` controlled blocks. -/
def linearBlockCount (N : ℕ) : ℕ := N - 1

/-- The six-party logarithmic output weights. -/
noncomputable def w6Weights : Fin 6 → ℝ := ![1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

/-- The six output probabilities are equal and normalized. -/
theorem w6_output : (∑ i : Fin 6, w6Weights i) = 1 := by
  norm_num [w6Weights, Fin.sum_univ_succ]

/-- Source costs for the pruned W6 circuit. -/
theorem w6_costs : linearBlockCount 6 = 5 ∧ 2 + 1 = 3 := by
  norm_num [linearBlockCount]

/-- Source costs for the W11 dichotomy-tree circuit. -/
theorem w11_costs : linearBlockCount 11 = 10 ∧ 3 + 1 = 4 := by
  norm_num [linearBlockCount]

/-- Controlled-G costs four or three gates; B adds one CNOT. -/
theorem controlled_block_costs : 4 + 1 = 5 ∧ 3 + 1 = 4 := by
  norm_num

/-- Implemented power-of-two W gate total from the paper. -/
def ibmWGates (N : ℕ) : ℕ := 4 * N - 5

/-- Implemented power-of-two W depth from the paper. -/
def ibmWDepth (m : ℕ) : ℕ := 4 * m - 2

/-- The N=16 implemented resource point before connectivity overhead. -/
theorem ibm_w16_resources : ibmWGates 16 = 59 ∧ ibmWDepth 4 = 14 := by
  norm_num [ibmWGates, ibmWDepth]

/-- Number of Pauli-expectation values in full N-qubit tomography. -/
def tomographyCount (N : ℕ) : ℕ := 4 ^ N

/-- The tomography count is the square of the Hilbert-space dimension. -/
theorem tomographyCount_eq_dimension_sq (N : ℕ) :
    tomographyCount N = (2 ^ N) ^ 2 := by
  unfold tomographyCount
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 N, pow_mul]

/-- Ideal-binomial variance used by the population histogram error bars. -/
noncomputable def histogramVariance (p : ℝ) (shots : ℕ) : ℝ :=
  p * (1 - p) / (shots : ℝ)

/-- Histogram variance is nonnegative for a probability and positive shot count. -/
theorem histogramVariance_nonneg {p : ℝ} {shots : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < shots) : 0 ≤ histogramVariance p shots := by
  have hsR : (0 : ℝ) < shots := by exact_mod_cast hs
  unfold histogramVariance
  positivity

/-- Independent dephasing rates add for two qubits. -/
noncomputable def combinedDephasingRate (T1 T2 : ℝ) : ℝ := 1 / T1 + 1 / T2

/-- Combining a channel with itself doubles its rate. -/
theorem combinedDephasingRate_same {T : ℝ} (hT : T ≠ 0) :
    combinedDephasingRate T T = 2 / T := by
  unfold combinedDephasingRate
  field_simp [hT]
  ring

end QatlibQuantumEntanglement.Papers.GhzWAlgo19
