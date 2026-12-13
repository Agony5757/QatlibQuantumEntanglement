module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tripartite Hardy amplitudes in the rotated product basis

ArXiv:2504.19491v1, §III Eqs. (6), (9)–(12). The coefficients
`a`, `b`, `c` represent the three cotangents in (11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HardySelf25

/-- The contraction of the seven unnormalized coefficients in (11) with
three real local coordinate pairs. -/
noncomputable def contraction (a b c x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : ℝ :=
  x₀*y₀*z₀ + a*x₁*y₀*z₀ + b*x₀*y₁*z₀ + c*x₀*y₀*z₁ +
    a*b*x₁*y₁*z₀ + b*c*x₀*y₁*z₁ + a*c*x₁*y₀*z₁

/-- The unnormalized amplitude lacks only the highest rotated-basis term. -/
theorem contraction_eq (a b c x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    contraction a b c x₀ x₁ y₀ y₁ z₀ z₁ =
      (x₀ + a*x₁) * (y₀ + b*y₁) * (z₀ + c*z₁) - a*b*c*x₁*y₁*z₁ := by
  unfold contraction
  ring

/-- The three pair zeros hold uniformly in each unobserved coordinate, and
the all-negative rotated outcome has zero amplitude. -/
theorem forbidden_amplitudes (a b c p q r s t u : ℝ)
    (ha : a*q = p) (hb : b*s = r) (hc : c*u = t) :
    (∀ z₀ z₁, contraction a b c 1 0 r (-s) z₀ z₁ = 0) ∧
    (∀ x₀ x₁, contraction a b c x₀ x₁ 1 0 t (-u) = 0) ∧
    (∀ y₀ y₁, contraction a b c p (-q) y₀ y₁ 1 0 = 0) ∧
    contraction a b c 0 1 0 1 0 1 = 0 := by
  have ha' : p + a * (-q) = 0 := by linarith only [ha]
  have hb' : r + b * (-s) = 0 := by linarith only [hb]
  have hc' : t + c * (-u) = 0 := by linarith only [hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros
    rw [contraction_eq, hb']
    ring
  · intros
    rw [contraction_eq, hc']
    ring
  · intros
    rw [contraction_eq, ha']
    ring
  · norm_num [contraction]

/-- The three unrotated positive coordinates give the product of their
cosine coefficients, before the state normalization in (11). -/
theorem success_amplitude (a b c p q r s t u : ℝ)
    (ha : a*q = p) (hb : b*s = r) (hc : c*u = t) :
    contraction a b c p (-q) r (-s) t (-u) = p*r*t := by
  have ha' : p + a * (-q) = 0 := by linarith only [ha]
  rw [contraction_eq, ha', ← ha, ← hb, ← hc]
  ring

/-- The coefficient sum of squares is always a valid positive normalization. -/
theorem normFactor_pos (a b c : ℝ) :
    0 < 1 + a^2 + b^2 + c^2 + (a*b)^2 + (b*c)^2 + (a*c)^2 := by
  linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg (a*b),
    sq_nonneg (b*c), sq_nonneg (a*c)]

end QatlibQuantumEntanglement.Papers.HardySelf25
