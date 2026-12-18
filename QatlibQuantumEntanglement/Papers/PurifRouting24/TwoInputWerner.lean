module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-input Werner purification and swapping

ArXiv:2408.08243v2, Eqs. (1)–(3): scalar fidelity and success-probability
updates used by the scheduling and routing algorithms.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PurifRouting24

/-- Success probability of the bilateral-CNOT purification step. -/
noncomputable def purificationSuccess (f₁ f₂ : ℝ) : ℝ :=
  (8 * f₁ * f₂ - 2 * f₁ - 2 * f₂ + 5) / 9

/-- Accepted fidelity of the bilateral-CNOT purification step. -/
noncomputable def purifiedFidelity (f₁ f₂ : ℝ) : ℝ :=
  (f₁ * f₂ + (1 - f₁) * (1 - f₂) / 9) /
    (f₁ * f₂ + (f₁ + f₂ - 2 * f₁ * f₂) / 3 + 5 * (1 - f₁) * (1 - f₂) / 9)

/-- Fidelity after swapping two Werner links. -/
noncomputable def swapFidelity (f₁ f₂ : ℝ) : ℝ :=
  1 / 4 + (4 * f₁ - 1) * (4 * f₂ - 1) / 12

/-- The success denominator is strictly positive for physical Werner fidelities. -/
theorem purificationSuccess_pos {f₁ f₂ : ℝ} (hf₁ : 1 / 4 ≤ f₁) (hf₂ : 1 / 4 ≤ f₂) :
    0 < purificationSuccess f₁ f₂ := by
  have hprod : 0 ≤ (f₁ - 1 / 4) * (f₂ - 1 / 4) :=
    mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr hf₂)
  unfold purificationSuccess
  nlinarith

/-- Purification is symmetric in its two inputs. -/
theorem purificationSuccess_symm (f₁ f₂ : ℝ) :
    purificationSuccess f₁ f₂ = purificationSuccess f₂ f₁ := by
  unfold purificationSuccess
  ring

/-- Accepted fidelity is symmetric in its two inputs. -/
theorem purifiedFidelity_symm (f₁ f₂ : ℝ) :
    purifiedFidelity f₁ f₂ = purifiedFidelity f₂ f₁ := by
  unfold purifiedFidelity
  ring

/-- Ideal inputs are accepted with unit probability. -/
theorem purificationSuccess_one : purificationSuccess 1 1 = 1 := by
  norm_num [purificationSuccess]

/-- Ideal inputs retain unit fidelity. -/
theorem purifiedFidelity_one : purifiedFidelity 1 1 = 1 := by
  norm_num [purifiedFidelity]

/-- Equal inputs strictly improve in the entangled, non-unit interval. -/
theorem purifiedFidelity_self_gt {f : ℝ} (hf : 1 / 2 < f) (hf1 : f < 1) :
    f < purifiedFidelity f f := by
  have hf4 : 1 / 4 ≤ f := by linarith
  have hden : 0 < f * f + (f + f - 2 * f * f) / 3 + 5 * (1 - f) * (1 - f) / 9 := by
    have hs := purificationSuccess_pos hf4 hf4
    unfold purificationSuccess at hs
    convert hs using 1; ring
  unfold purifiedFidelity
  rw [lt_div_iff₀ hden]
  have hprod : 0 < (1 - f) * (2 * f - 1) * (4 * f - 1) := by
    exact mul_pos (mul_pos (sub_pos.mpr hf1) (by linarith)) (by linarith)
  nlinarith

/-- Swapping two ideal Werner links is lossless. -/
theorem swapFidelity_one : swapFidelity 1 1 = 1 := by
  norm_num [swapFidelity]

/-- Swapping two midpoint Werner links gives fidelity one third. -/
theorem swapFidelity_half : swapFidelity (1 / 2) (1 / 2) = 1 / 3 := by
  norm_num [swapFidelity]

end QatlibQuantumEntanglement.Papers.PurifRouting24
