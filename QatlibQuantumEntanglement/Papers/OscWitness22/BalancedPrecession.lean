module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced normal-mode precession

Jayachandran, Zaw and Scarani, arXiv:2210.10357v4, §§II–III,
Eqs. (2)–(3), (6)–(9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OscWitness22

open Matrix MeasureTheory
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- Amount credited for a positive quadrature outcome, including the half credit at zero. -/
noncomputable def positiveCredit (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- The three equally spaced quadrature samples of the classical precession. -/
noncomputable def quadratureScore (x y : ℝ) : ℝ :=
  (positiveCredit x + positiveCredit (-x / 2 + Real.sqrt 3 * y / 2) +
    positiveCredit (-x / 2 - Real.sqrt 3 * y / 2)) / 3

/-- Three real samples with zero sum have total positive credit at most two. -/
theorem positiveCredit_sum_le_two {x y z : ℝ} (h : x + y + z = 0) :
    positiveCredit x + positiveCredit y + positiveCredit z ≤ 2 := by
  unfold positiveCredit
  split_ifs <;> linarith

/-- The classical precession score at three times obeys the bound in Eq. (2). -/
theorem quadratureScore_le (x y : ℝ) : quadratureScore x y ≤ 2 / 3 := by
  unfold quadratureScore
  exact div_le_div_of_nonneg_right (positiveCredit_sum_le_two (by ring)) (by norm_num)

/-- A positive normalized phase-space density obeys the three-time
classical bound, with any reference measure for which the score is integrable. -/
theorem averageQuadrature_le_of_nonnegative_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (x y p : X → ℝ) (hp : ∀ᵐ w ∂μ, 0 ≤ p w)
    (hi : Integrable p μ) (hscore : Integrable (fun w => p w * quadratureScore (x w) (y w)) μ)
    (hn : ∫ w, p w ∂μ = 1) :
    (∫ w, p w * quadratureScore (x w) (y w) ∂μ) ≤ 2 / 3 := by
  calc
    _ ≤ ∫ w, (2 / 3 : ℝ) * p w ∂μ := by
      apply integral_mono_ae hscore (hi.const_mul (2 / 3))
      filter_upwards [hp] with w hw
      rw [mul_comm (2 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (quadratureScore_le (x w) (y w)) hw
    _ = 2 / 3 := by rw [integral_const_mul, hn, mul_one]

/-- The trace-overlap expression in Eq. (9), for finite positive matrices
after the two displacements and the parity conjugation. -/
noncomputable def balancedPhaseWeight {I J : Type*} [Fintype I] [Fintype J]
    (p : J → ℝ) (R S : J → Matrix I I ℂ) : ℝ :=
  (2 / Real.pi) * ∑ j, p j * (R j * S j).trace.re

/-- Pointwise positivity of the balanced-mode overlap for a finite
separable mixture. The conjugating operators can depend on the phase point. -/
theorem balancedPhaseWeight_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (p : J → ℝ) (ρ σ U V : J → Matrix I I ℂ)
    (hp : ∀ j, 0 ≤ p j) (hρ : ∀ j, (ρ j).PosSemidef) (hσ : ∀ j, (σ j).PosSemidef) :
    0 ≤ balancedPhaseWeight p (fun j => U j * ρ j * (U j)ᴴ) (fun j => V j * σ j * (V j)ᴴ) := by
  apply mul_nonneg (div_nonneg (by norm_num) Real.pi_nonneg)
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j) (Complex.nonneg_iff.mp
      (trace_mul_posSemidef_nonneg ((hρ j).mul_mul_conjTranspose_same (U j))
        ((hσ j).mul_mul_conjTranspose_same (V j)))).1

end QatlibQuantumEntanglement.Papers.OscWitness22
