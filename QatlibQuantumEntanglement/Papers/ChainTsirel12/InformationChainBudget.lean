module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite information budgets from chain-rule data

Wakakuwa and Murao, arXiv:1207.2286v3, Theorem 3.1 and the chain-rule
reduction to information causality.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChainTsirel12

/-- Symmetry of conditional information converts the total newly
available information into the message term after no-signaling. -/
theorem message_budget (Ixb Ixbm Imxb Imb bits : ℝ)
    (hchain : Ixbm-Ixb = Imxb-Imb) (hno : Ixb=0) (hmessage : Imxb≤bits) (hbase : 0≤Imb) :
    Ixbm≤bits := by
  linarith

/-- Finite successive conditional information increments telescope. -/
theorem increments_telescope (I : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (I (i+1)-I i) = I n-I 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- When independent-input terms are bounded by their respective
chain increments, the sum lies within the total message budget. -/
theorem independent_input_budget (I one : ℕ → ℝ) (n : ℕ) (bits : ℝ)
    (h₀ : I 0=0) (hend : I n≤bits) (hincr : ∀ i<n, one i ≤ I (i+1)-I i) :
    ∑ i ∈ Finset.range n, one i ≤ bits := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (I (i+1)-I i) :=
      Finset.sum_le_sum fun i hi => hincr i (Finset.mem_range.mp hi)
    _ = I n := by rw [increments_telescope,h₀,sub_zero]
    _ ≤ _ := hend

end QatlibQuantumEntanglement.Papers.ChainTsirel12
