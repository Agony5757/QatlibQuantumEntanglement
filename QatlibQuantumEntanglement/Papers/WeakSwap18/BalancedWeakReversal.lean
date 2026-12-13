module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The balanced no-jump branch of weak-measurement recovery

ArXiv:1807.07827v1, §III, Eqs. (9)–(12).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeakSwap18

open Matrix
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The no-click weak measurement branch. -/
noncomputable def noClick (w : ℝ) : Qubit := !![1,0;0,(Real.sqrt (1-w) : ℂ)]

/-- The no-jump amplitude-damping branch. -/
noncomputable def noJump (p : ℝ) : Qubit := !![1,0;0,(Real.sqrt (1-p) : ℂ)]

/-- The selected reverse-weak-measurement branch. -/
noncomputable def reversal (r : ℝ) : Qubit := !![(Real.sqrt (1-r) : ℂ),0;0,1]

/-- Reversal matched to the product attenuation makes the selected
no-jump branch an exact scalar multiple of the identity. -/
theorem balanced_no_jump (p w : ℝ) (hp : p ≤ 1) :
    reversal (1-(1-p)*(1-w)) * noJump p * noClick w =
      (Real.sqrt (1-p) * Real.sqrt (1-w) : ℝ) • (1 : Qubit) := by
  have hr :
      Real.sqrt (1-(1-(1-p)*(1-w))) = Real.sqrt (1-p) * Real.sqrt (1-w) := by
    rw [show 1-(1-(1-p)*(1-w)) = (1-p)*(1-w) by ring,
      Real.sqrt_mul (sub_nonneg.mpr hp)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reversal, noJump, noClick, hr, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Real.sqrt_mul (sub_nonneg.mpr hp), Complex.ofReal_mul]

/-- Pairing the complete selected no-jump operation with any input
operator scales it by the exact survival factor. -/
theorem selected_state (p w : ℝ) (hp : p ≤ 1) (hw : w ≤ 1) (ρ : Qubit) :
    let K := reversal (1-(1-p)*(1-w)) * noJump p * noClick w
    K * ρ * Kᴴ = ((1-p)*(1-w) : ℝ) • ρ := by
  dsimp only
  rw [balanced_no_jump p w hp]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  rw [← pow_two, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp),
    Real.sq_sqrt (sub_nonneg.mpr hw)]

end QatlibQuantumEntanglement.Papers.WeakSwap18
