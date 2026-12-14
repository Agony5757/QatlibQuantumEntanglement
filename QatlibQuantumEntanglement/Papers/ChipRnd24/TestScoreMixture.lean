module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Honest score distribution mixture and conditional test frequencies

ArXiv:2411.13712v1, §VIII A, p. 10, the honest score distribution
`p_hon = (1 - γ, γ ω^hon)` preceding Eqs. (7)–(8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChipRnd24

/-- Honest score distribution over `Option α`, where `none` represents the
generation-round symbol `⊥` and `some c` represents test score `c ∈ C'`. -/
def honestScore {α : Type*} (γ : ℝ) (ω : α → ℝ) : Option α → ℝ
  | none => 1 - γ
  | some c => γ * ω c

/-- Total probability mass of the test-round scores equals `γ` when `ω` is normalized. -/
theorem honestScore_test_mass {α : Type*} [Fintype α] (γ : ℝ) (ω : α → ℝ)
    (hω : ∑ c : α, ω c = 1) :
    (∑ c : α, honestScore γ ω (some c)) = γ := by
  simp only [honestScore, ← Finset.mul_sum, hω, mul_one]

/-- The honest score distribution `p_hon = (1 - γ, γ ω^hon)` sums to `1`. -/
theorem honestScore_sum_one {α : Type*} [Fintype α] (γ : ℝ) (ω : α → ℝ)
    (hω : ∑ c : α, ω c = 1) :
    honestScore γ ω none + (∑ c : α, honestScore γ ω (some c)) = 1 := by
  rw [honestScore_test_mass γ ω hω]
  simp only [honestScore]
  ring

/-- Conditioning a test-round score probability on the nonzero test probability `γ`
recovers the conditional score frequency `ω c`. -/
theorem honestScore_conditional {α : Type*} (γ : ℝ) (hγ : γ ≠ 0) (ω : α → ℝ) (c : α) :
    honestScore γ ω (some c) / γ = ω c := by
  simp only [honestScore]
  field_simp

end QatlibQuantumEntanglement.Papers.ChipRnd24
