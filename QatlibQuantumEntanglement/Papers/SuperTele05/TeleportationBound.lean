module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli involution and finite teleportation-chain accounting

ArXiv:quant-ph/0611081v1, Remarks 1–2 and Figs. 2–4. The additive label model
isolates the repeated-Pauli cancellation and singlet counts used by the relay.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SuperTele05

/-- Action of a two-bit Pauli label on another label in the involutive model. -/
def pauliApply (x state : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := x + state

/-- Applying the same Pauli label twice restores the original label. -/
theorem pauliApply_involution (x state : ZMod 2 × ZMod 2) :
    pauliApply x (pauliApply x state) = state := by
  have h : x + x = 0 := by
    fin_cases x <;> decide
  unfold pauliApply
  rw [← add_assoc, h, zero_add]

/-- The number of singlets in a uniform chain with one singlet per adjacent pair. -/
def chainSinglets (nodes : ℕ) : ℕ := nodes - 1

/-- Adding one node adds exactly one singlet to a nonempty uniform chain. -/
theorem chainSinglets_add_node {nodes : ℕ} (hn : 0 < nodes) :
    chainSinglets (nodes + 1) = chainSinglets nodes + 1 := by
  unfold chainSinglets
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel hn]

/-- A nonempty chain has one fewer singlet than nodes. -/
theorem chainSinglets_add_one {nodes : ℕ} (hn : 0 < nodes) :
    chainSinglets nodes + 1 = nodes := by
  exact Nat.sub_add_cancel hn

/-- The printed two-ABE superactivation example uses seven initial singlets. -/
def superactivationSinglets : ℕ := 7

/-- The displayed activation construction requires three shared parties. -/
def requiredSharedParties : ℕ := 3

/-- The seven-singlet construction has eight nodes before ABE replacements. -/
theorem superactivation_nodes : chainSinglets 8 = superactivationSinglets := by
  norm_num [chainSinglets, superactivationSinglets]

end QatlibQuantumEntanglement.Papers.SuperTele05
