module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conditional CHSH success with a finite memory

ArXiv:quant-ph/0205016v3, the linearized CHSH test and finite history model.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MemoryBell02

open QatlibQuantumEntanglement.Papers.CausalChsh25

/-- The finite hidden-label success probability under a specified history. -/
noncomputable def success {L : Type*} [Fintype L] (w : L → ℝ) (a b : L → Bool → Bool) : ℝ :=
  ∑ k, w k * (winCount (a k) (b k) : ℝ) / 4

/-- Even history-dependent local response functions obey the
same conditional bound when the fresh questions are uniform. -/
theorem conditional_success_le {L : Type*} [Fintype L]
    (w : L → ℝ) (a b : L → Bool → Bool) (hw : ∀ k, 0≤w k)
    (hn : ∑ k, w k=1) : success w a b≤3/4 := by
  unfold success
  calc
    _ ≤ ∑ k, w k*(3/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have h : (winCount (a k) (b k) : ℝ) ≤ 3 := by exact_mod_cast classical_winCount_le (a k) (b k)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by norm_num)) (hw k)
    _ = _ := by rw [← Finset.sum_mul,hn,one_mul]

/-- Normalized averaging over a finite set of all previous histories
preserves the conditional one-round bound. -/
theorem histories_success_le {H L : Type*} [Fintype H] [Fintype L]
    (p : H → ℝ) (w : H → L → ℝ) (a b : H → L → Bool → Bool)
    (hp : ∀ h, 0≤p h) (hpn : ∑ h, p h=1)
    (hw : ∀ h k, 0≤w h k) (hwn : ∀ h, ∑ k, w h k=1) :
    ∑ h, p h * success (w h) (a h) (b h)≤3/4 := by
  calc
    _ ≤ ∑ h, p h*(3/4 : ℝ) :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (conditional_success_le (w h) (a h) (b h) (hw h) (hwn h)) (hp h)
    _ = _ := by rw [← Finset.sum_mul,hpn,one_mul]

end QatlibQuantumEntanglement.Papers.MemoryBell02
