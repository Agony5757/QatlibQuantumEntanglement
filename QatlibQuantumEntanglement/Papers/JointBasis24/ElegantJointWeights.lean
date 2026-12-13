module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schmidt probabilities of the phase-dependent elegant joint measurement

Kundu and Sarkar, arXiv:2406.00838v1, Eqs. (1)–(2).
The unit complex phase `z` specializes to the phase in the paper.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.JointBasis24

/-- The amplitudes of the two orthogonal product vectors in (1). -/
noncomputable def amplitude (z : ℂ) (sign : ℝ) : ℂ :=
  ((Real.sqrt 3 : ℂ) + (sign : ℂ) * z) / (2 * (Real.sqrt 2 : ℂ))

/-- The two squared Schmidt amplitudes at a unit complex phase. -/
theorem amplitude_probabilities (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (amplitude z 1) = 1 / 2 + Real.sqrt 3 * z.re / 4 ∧
    Complex.normSq (amplitude z (-1)) = 1 / 2 - Real.sqrt 3 * z.re / 4 := by
  have h₂ : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h₃ : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.normSq_apply] at hz
  constructor
  · rw [amplitude, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, h₂]
    simp [Complex.normSq_apply]
    nlinarith only [h₃, hz]
  · rw [amplitude, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, h₂]
    simp [Complex.normSq_apply]
    nlinarith only [h₃, hz]

/-- For every phase the two orthogonal product components have unit total mass. -/
theorem amplitude_normalized (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (amplitude z 1) + Complex.normSq (amplitude z (-1)) = 1 := by
  obtain ⟨hp, hm⟩ := amplitude_probabilities z hz
  rw [hp, hm]
  ring

/-- The imaginary unit phase gives the equal Schmidt probabilities of the
Bell-state endpoint. -/
theorem bell_endpoint :
    Complex.normSq (amplitude Complex.I 1) = 1 / 2 ∧
    Complex.normSq (amplitude Complex.I (-1)) = 1 / 2 := by
  simpa using amplitude_probabilities Complex.I (by simp)

end QatlibQuantumEntanglement.Papers.JointBasis24
