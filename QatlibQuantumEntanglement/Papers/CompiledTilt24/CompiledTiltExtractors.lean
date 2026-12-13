module

public import QatlibQuantumEntanglement.Papers.RobustSvet24.SvetlichnyThreeParty
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The algebraic extractor squares for the compiled tilted tests

ArXiv:2406.04986v3, Eqs. (3.16), (4.7)–(4.8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CompiledTilt24

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two rescaled Bob combinations appearing in (3.16). -/
noncomputable def zExtractor (c : ℝ) (B₀ B₁ : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 / (2 * c) : ℝ) • (B₀ + B₁)

/-- The difference extractor with the sine scale. -/
noncomputable def xExtractor (s : ℝ) (B₀ B₁ : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 / (2 * s) : ℝ) • (B₀ - B₁)

/-- The square of each extractor has the identity term and opposite signs
of the raw anticommutator appearing in the robustness calculation. -/
theorem extractor_squares (c s : ℝ) (B₀ B₁ : Matrix I I ℂ)
    (h₀ : B₀ * B₀ = 1) (h₁ : B₁ * B₁ = 1) :
    zExtractor c B₀ B₁ * zExtractor c B₀ B₁ =
      (1 / (2 * c) : ℝ) ^ 2 • (2 + (B₀ * B₁ + B₁ * B₀)) ∧
    xExtractor s B₀ B₁ * xExtractor s B₀ B₁ =
      (1 / (2 * s) : ℝ) ^ 2 • (2 - (B₀ * B₁ + B₁ * B₀)) := by
  obtain ⟨hz,hx⟩ := QatlibQuantumEntanglement.Papers.RobustSvet24.involution_squares B₀ B₁ h₀ h₁
  simp only [zExtractor, xExtractor, Matrix.smul_mul, Matrix.mul_smul, hz, hx,
    smul_smul, pow_two, and_self]

/-- The two rescaled extractors anticommute exactly for involutive Bob
observables, independently of the scaling parameters. -/
theorem extractor_anticommutator (c s : ℝ) (B₀ B₁ : Matrix I I ℂ)
    (h₀ : B₀ * B₀ = 1) (h₁ : B₁ * B₁ = 1) :
    zExtractor c B₀ B₁ * xExtractor s B₀ B₁ +
      xExtractor s B₀ B₁ * zExtractor c B₀ B₁ = 0 := by
  have h : (B₀+B₁)*(B₀-B₁) + (B₀-B₁)*(B₀+B₁) = 0 := by
    calc
      _ = B₀*B₀ + B₀*B₀ - (B₁*B₁ + B₁*B₁) := by noncomm_ring
      _ = 0 := by rw [h₀, h₁, sub_self]
  simp only [zExtractor, xExtractor, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (1 / (2 * s) : ℝ) (1 / (2 * c) : ℝ), ← smul_add, h, smul_zero]

end QatlibQuantumEntanglement.Papers.CompiledTilt24
