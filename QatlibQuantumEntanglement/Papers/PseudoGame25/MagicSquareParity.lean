module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The classical Mermin–Peres magic square value

ArXiv:2509.18033v2, §II.B and the MPMG admissibility conditions in §III.A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PseudoGame25

open scoped BigOperators

/-- A fixed output bit at each square for each player. True encodes −1. -/
abbrev Answers := Fin 3 → Fin 3 → Bool

/-- The corresponding scalar outcome. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- Every row of Alice's output has product +1. -/
def AliceParity (a : Answers) : Prop := ∀ i, ∏ j, sign (a i j) = 1

/-- Every column of Bob's output has product −1. -/
def BobParity (b : Answers) : Prop := ∀ j, ∏ i, sign (b i j) = -1

/-- The fraction of uniform questions on which the two promised-parity
outputs agree at their common position. -/
def agreement (a b : Answers) : ℚ :=
  ((Finset.univ.filter fun q : Fin 3 × Fin 3 => a q.1 q.2 = b q.1 q.2).card : ℚ) / 9

/-- Opposite global products force a disagreeing cell. -/
theorem exists_disagreement (a b : Answers) (ha : AliceParity a) (hb : BobParity b) :
    ∃ i j, a i j ≠ b i j := by
  by_contra! h
  have hs : (∏ i, ∏ j, sign (a i j)) = ∏ j, ∏ i, sign (b i j) := by
    simp_rw [h]
    exact Finset.prod_comm
  unfold AliceParity at ha
  unfold BobParity at hb
  simp only [ha, hb] at hs
  norm_num [Fin.prod_univ_succ] at hs

/-- The uniform agreement probability of every parity-respecting
deterministic classical strategy is at most 8/9. -/
theorem agreement_le_eight_ninths (a b : Answers) (ha : AliceParity a) (hb : BobParity b) :
    agreement a b ≤ 8 / 9 := by
  obtain ⟨i, j, hij⟩ := exists_disagreement a b ha hb
  have hsub : (Finset.univ.filter fun q : Fin 3 × Fin 3 => a q.1 q.2 = b q.1 q.2) ⊂
      Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hm : (i, j) ∈ (Finset.univ.filter fun q : Fin 3 × Fin 3 => a q.1 q.2 = b q.1 q.2) := by
      rw [he]
      exact Finset.mem_univ _
    exact hij (Finset.mem_filter.mp hm).2
  have hc := Finset.card_lt_card hsub
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((Finset.univ.filter fun q : Fin 3 × Fin 3 => a q.1 q.2 = b q.1 q.2).card : ℚ) ≤ 8 := by
    exact_mod_cast (show _ ≤ 8 by omega : (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
      a q.1 q.2 = b q.1 q.2).card ≤ 8)
  unfold agreement
  linarith

/-- An explicit one-disagreement assignment attains 8/9 with both
parity constraints. -/
theorem agreement_attained :
    ∃ a b : Answers, AliceParity a ∧ BobParity b ∧ agreement a b = 8 / 9 := by
  let a : Answers := fun i j => decide (i = 0 ∧ j ≠ 2)
  let b : Answers := fun i _ => decide (i = 0)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.prod_univ_succ, sign, a]
  · intro j
    norm_num [Fin.prod_univ_succ, sign, b]
  · have hc : (Finset.univ.filter fun q : Fin 3 × Fin 3 => a q.1 q.2 = b q.1 q.2).card = 8 := by
      decide +kernel
    unfold agreement
    rw [hc]
    norm_num

end QatlibQuantumEntanglement.Papers.PseudoGame25
