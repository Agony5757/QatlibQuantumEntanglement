module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eight-port homodyne emulation identities

ArXiv:1612.08410v1, Eqs. (1)–(2): balanced complex-amplitude combinations and
Gaussian thermal-postselection probabilities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NoMemoryDist16

/-- Constructive output of a balanced beam splitter. -/
noncomputable def beamPlus (x y : ℝ) : ℝ := (x + y) / Real.sqrt 2

/-- Destructive output of a balanced beam splitter. -/
noncomputable def beamMinus (x y : ℝ) : ℝ := (x - y) / Real.sqrt 2

/-- Balanced beam splitting preserves squared quadrature amplitude. -/
theorem beam_amplitude_sq_add (x y : ℝ) :
    beamPlus x y ^ 2 + beamMinus x y ^ 2 = x ^ 2 + y ^ 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  unfold beamPlus beamMinus
  field_simp
  nlinarith

/-- The two input amplitudes are recovered from the balanced outputs. -/
theorem beam_inputs_recover (x y : ℝ) :
    beamPlus x y + beamMinus x y = Real.sqrt 2 * x ∧
      beamPlus x y - beamMinus x y = Real.sqrt 2 * y := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  unfold beamPlus beamMinus
  constructor
  · field_simp
    linear_combination -x * hs
  · field_simp
    linear_combination -y * hs

/-- Gaussian acceptance for the two destructive output ports. -/
noncomputable def acceptanceProbability (nbar alpha beta : ℝ) : ℝ :=
  Real.exp (-alpha ^ 2 / nbar) * Real.exp (-beta ^ 2 / nbar)

/-- Gaussian acceptance is strictly positive. -/
theorem acceptanceProbability_pos (nbar alpha beta : ℝ) :
    0 < acceptanceProbability nbar alpha beta := by
  unfold acceptanceProbability
  positivity

/-- The product of the two port factors is one Gaussian in total squared amplitude. -/
theorem acceptanceProbability_eq_exp_add (nbar alpha beta : ℝ) (_hn : nbar ≠ 0) :
    acceptanceProbability nbar alpha beta = Real.exp (-(alpha ^ 2 + beta ^ 2) / nbar) := by
  unfold acceptanceProbability
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The thermal-acceptance prefactor is bounded by one for nonnegative occupation. -/
theorem thermalFraction_le_one {nbar : ℝ} (hn : 0 ≤ nbar) : nbar / (nbar + 1) ≤ 1 := by
  have hden : 0 < nbar + 1 := by linarith
  exact (div_le_one hden).2 (by linarith)

end QatlibQuantumEntanglement.Papers.NoMemoryDist16
