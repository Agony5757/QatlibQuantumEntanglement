module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite repeated-game probabilities for independent rounds

Araújo, Hirsch, and Quintino, arXiv:2005.13418v3, §4.1, when the round
win events factor.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SingleShot20

open Filter Topology

/-- Under independent all-win outcomes, the product of individual
success probabilities gives the combined success probability. -/
def allWin {I : Type*} [Fintype I] (p : I → ℝ) : ℝ := ∏ i, p i

/-- Every nonnegative product strategy whose per-round probability is
bounded by c has all-win probability at most c to the number of rounds. -/
theorem allWin_le {I : Type*} [Fintype I] (p : I → ℝ) (c : ℝ)
    (h₀ : ∀ i, 0≤p i) (hc : ∀ i, p i≤c) :
    allWin p ≤ c ^ Fintype.card I := by
  unfold allWin
  calc
    _ ≤ ∏ _i : I, c := Finset.prod_le_prod₀ (fun i _ => h₀ i) (fun i _ => hc i)
    _ = _ := by simp

/-- Identical independent rounds give exactly the same success power. -/
theorem allWin_const (p : ℝ) (n : ℕ) : allWin (fun _ : Fin n => p) = p^n := by
  simp [allWin]

/-- The independent all-win probability tends to zero for a fixed
success parameter below one. -/
theorem allWin_tendsto (p : ℝ) (h₀ : 0≤p) (h₁ : p<1) :
    Tendsto (fun n => allWin (fun _ : Fin n => p)) atTop (𝓝 0) := by
  simpa only [allWin_const] using tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁

end QatlibQuantumEntanglement.Papers.SingleShot20
