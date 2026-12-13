module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversible and erasing sequential CHSH strategies

The binary and trit classical models of arXiv:1806.05624v2,
Propositions 2, 3 and 6 and the partial-erasure discussion.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LandauerChsh18

/-- Number of the four input pairs for which the specified sequential
output bit is their conjunction. -/
def winCount (output : Bool → Bool → Bool) : ℕ :=
  (if output false false = false then 1 else 0) +
    (if output false true = false then 1 else 0) +
    (if output true false = false then 1 else 0) +
    (if output true true = true then 1 else 0)

private theorem perm_is_toggle (f : Bool ≃ Bool) (b : Bool) : f b = (f false ^^ b) := by
  have h : f false ≠ f true := fun h => Bool.false_ne_true (f.injective h)
  cases b
  · cases f false <;> simp
  · cases hf : f false <;> cases ht : f true <;> simp_all

/-- Any reversible single classical bit strategy, for all initial
states, controlled permutations and readouts, wins at most three inputs. -/
theorem reversible_bit_bound (s : Bool) (A B : Bool → Bool ≃ Bool) (readout : Bool → Bool) :
    winCount (fun a b => readout (B b (A a s))) ≤ 3 := by
  have h : (fun a b => readout (B b (A a s))) =
      fun a b => readout (B b false ^^ (A a false ^^ s)) := by
    funext a b
    rw [perm_is_toggle (B b) (A a s), perm_is_toggle (A a) s]
  rw [h]
  cases s <;> cases ha0 : A false false <;> cases ha1 : A true false <;>
    cases hb0 : B false false <;> cases hb1 : B true false <;>
    cases hr0 : readout false <;> cases hr1 : readout true <;>
    norm_num [winCount, ha0, ha1, hb0, hb1, hr0, hr1]

/-- One classical bit suffices for a perfect sequential strategy
with reset on the second input being zero. -/
def erasedBitOutput (a b : Bool) : Bool :=
  if b then a else false

/-- The two-state reset strategy wins all four pairs. -/
theorem erasedBit_wins : winCount erasedBitOutput = 4 := by decide

/-- The trit cyclic shift used as a reversible controlled operation. -/
def tritShift (control : Bool) (z : Fin 3) : Fin 3 :=
  if control then z + 1 else z

/-- The controlled trit shift is injective for either control value. -/
theorem tritShift_injective (c : Bool) : Function.Injective (tritShift c) := by
  cases c
  · intro x y h
    exact h
  · intro x y h
    exact add_right_cancel h

/-- Two controlled shifts, followed by reading whether the trit is
in state two, realize the conjunction without using reset. -/
theorem trit_wins :
    winCount (fun a b => decide (tritShift b (tritShift a 0) = 2)) = 4 := by decide

/-- For partial erasure, three inputs win with certainty and the
fourth wins with the erasure probability. -/
noncomputable def partialEraseWin (p : ℝ) : ℝ := (1 + 1 + p + 1) / 4

/-- The erasure probability in the source reproduces the reversible
quantum game value in the classical stochastic strategy. -/
theorem partialEraseWin_quantum_value :
    partialEraseWin (Real.sqrt 2 - 1) = 1 / 2 + Real.sqrt 2 / 4 := by
  unfold partialEraseWin
  ring

end QatlibQuantumEntanglement.Papers.LandauerChsh18
