module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum-sampling tails and the printed numerical example

ArXiv:2306.10455v1, Eqs. (3)–(5) and (13)–(15). The exact exponent calculations
separate the general tail formula from the inconsistent distance-five example.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OneWaySample23

/-- Classical sampling tail used by the paper. -/
noncomputable def classicalTail (delta : ℝ) (k : ℕ) : ℝ :=
  4 * Real.exp (-delta ^ 2 * k / 3)

/-- Quantum sampling tail is the square root of the classical tail. -/
noncomputable def quantumTail (delta : ℝ) (k : ℕ) : ℝ := Real.sqrt (classicalTail delta k)

/-- The square-root relation gives the paper's closed quantum-sampling exponent. -/
theorem quantumTail_eq_two_exp (delta : ℝ) (k : ℕ) :
    quantumTail delta k = 2 * Real.exp (-delta ^ 2 * k / 6) := by
  have hsq : classicalTail delta k = (2 * Real.exp (-delta ^ 2 * k / 6)) ^ 2 := by
    unfold classicalTail
    have hexp : Real.exp (-delta ^ 2 * k / 6) ^ 2 = Real.exp (-delta ^ 2 * k / 3) := by
      calc
        Real.exp (-delta ^ 2 * k / 6) ^ 2 =
            Real.exp (-delta ^ 2 * k / 6) * Real.exp (-delta ^ 2 * k / 6) := by ring
        _ = Real.exp (-delta ^ 2 * k / 6 + -delta ^ 2 * k / 6) := (Real.exp_add _ _).symm
        _ = Real.exp (-delta ^ 2 * k / 3) := by congr 1; ring
    rw [mul_pow, hexp]
    norm_num
  unfold quantumTail
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Code-distance saturation expressed as a sampling deviation. -/
noncomputable def samplingDelta (d M a : ℝ) : ℝ := ((d - 1) / 4 - a) / M

/-- Eq. (14) has exactly the squared-deviation exponent from Eq. (13). -/
theorem eq14_exponent (d M a : ℝ) (k : ℕ) (hM : M ≠ 0) :
    -((d - 1) / 4 - a) ^ 2 * k / (6 * M ^ 2) = -(samplingDelta d M a) ^ 2 * k / 6 := by
  unfold samplingDelta
  field_simp

/-- Exponent printed inside Eq. (15), without its leading minus sign. -/
noncomputable def printedSampleExponent : ℝ := 20000 / (12 * 25 ^ 2)

/-- The printed exponent is exactly eight thirds. -/
theorem printedSampleExponent_eq : printedSampleExponent = 8 / 3 := by
  norm_num [printedSampleExponent]

/-- Exponent obtained by substituting the displayed example into Eq. (14). -/
noncomputable def eq14SampleExponent : ℝ := 20000 * ((5 - 1) / 4 - 1 / 2) ^ 2 / (6 * 25 ^ 2)

/-- The actual Eq. (14) substitution is four thirds, not eight thirds. -/
theorem eq14SampleExponent_eq : eq14SampleExponent = 4 / 3 := by
  norm_num [eq14SampleExponent]

/-- The two exact exponents disagree in the source's numerical example. -/
theorem sample_exponents_disagree : printedSampleExponent ≠ eq14SampleExponent := by
  rw [printedSampleExponent_eq, eq14SampleExponent_eq]
  norm_num

end QatlibQuantumEntanglement.Papers.OneWaySample23
