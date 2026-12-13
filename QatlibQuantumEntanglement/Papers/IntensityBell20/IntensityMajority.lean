module

public import QatlibQuantumEntanglement.Papers.BellAssump24.FactorizedCorrelators
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# Finite intensity readout and its deterministic Bell bound

Patrick and Cabello, arXiv:2004.13443v3, the intensity-comparison
rule and odd/even discussion in §II.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.IntensityBell20

open QatlibQuantumEntanglement.Papers.BellAssump24

/-- Binary output assigned by comparing the two measured intensities. -/
def readout (n₀ n₁ : ℕ) : Bool := decide (n₀ < n₁)

/-- An odd detected total makes a tie impossible. -/
theorem odd_no_tie (n₀ n₁ : ℕ) (h : Odd (n₀+n₁)) : n₀ ≠ n₁ := by
  rintro rfl
  obtain ⟨k,hk⟩ := h
  omega

/-- Swapping the channels for an odd total flips the deterministic bit. -/
theorem odd_swap (n₀ n₁ : ℕ) (h : Odd (n₀+n₁)) :
    readout n₁ n₀ = !(readout n₀ n₁) := by
  have hd := odd_no_tie n₀ n₁ h
  by_cases hlt : n₀<n₁
  · simp [readout,hlt,not_lt_of_ge hlt.le]
  · have hr : n₁<n₀ := lt_of_le_of_ne (le_of_not_gt hlt) hd.symm
    simp [readout,hlt,hr]

/-- Deterministic local comparison of observed intensities obeys the
finite common-label CHSH bound. -/
theorem intensity_chsh_le {H : Type*} [Fintype H] (w : H → ℝ)
    (a₀ a₁ b₀ b₁ : H → Bool → ℕ) (hw : ∀ h, 0≤w h) (hn : ∑ h, w h=1) :
    let a : H → Bool → ℝ := fun h x => if readout (a₀ h x) (a₁ h x) then -1 else 1
    let b : H → Bool → ℝ := fun h y => if readout (b₀ h y) (b₁ h y) then -1 else 1
    |value (correlation w a b)|≤2 := by
  dsimp only
  apply factorized_abs_le w _ _ hw hn <;> intro h x <;> split <;> norm_num

end QatlibQuantumEntanglement.Papers.IntensityBell20
