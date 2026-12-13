module

public import QatlibQuantumEntanglement.Papers.SicWitness20.IsotropicDetection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isotropic Bell probabilities and their white-noise values

The isotropic mixture and the rank-one measurement reduction in arXiv:quant-ph/0508210v2,
§IV.A–B. The shared isotropic-state definition is imported.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.IsotropBell05

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open QatlibQuantumEntanglement.Papers.SicWitness20 (isotropicState)
open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem trace_flip_pairing (E F : Matrix I I ℂ) :
    (QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip * (E ⊗ₖ F)).trace = (E * F).trace := by
  have h (a b : I × I) : a = b.swap ↔ b = a.swap :=
    Prod.swap_eq_iff_eq_swap.symm.trans eq_comm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, h, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq', Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The maximally entangled component evaluates local effects through
the trace of one transposed effect times the other. -/
theorem maximallyEntangled_joint (E F : Matrix I I ℂ) :
    (maximallyEntangledProjector * (E ⊗ₖ F)).trace =
      (E.transpose * F).trace / (Fintype.card I : ℂ) := by
  have hpt : partialTransposeRef (E ⊗ₖ F) = E.transpose ⊗ₖ F := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  have h := trace_mul_partialTranspose (maximallyEntangledProjector (I := I)) (E ⊗ₖ F)
  rw [hpt, partialTranspose_maximallyEntangledProjector, Matrix.smul_mul, Matrix.trace_smul,
    trace_flip_pairing, smul_eq_mul] at h
  rw [← h, div_eq_mul_inv, mul_comm]

/-- The exact joint outcome pairing in the isotropic mixture,
for all finite local effects and every real mixture parameter. -/
theorem joint_isotropic (α : ℝ) (E F : Matrix I I ℂ) :
    (isotropicState α * (E ⊗ₖ F)).trace =
      (((1 - α) / (Fintype.card I : ℝ) ^ 2 : ℝ) : ℂ) * E.trace * F.trace +
      (α : ℂ) * ((E.transpose * F).trace / (Fintype.card I : ℂ)) := by
  rw [isotropicState, Matrix.add_mul, Matrix.trace_add]
  simp only [Matrix.smul_mul, Matrix.trace_smul, one_mul, Matrix.trace_kronecker, smul_eq_mul]
  rw [maximallyEntangled_joint, mul_assoc]

/-- The six-term CH expression in the paper's first probability table. -/
noncomputable def chValue (α : ℝ) (E E' F F' : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  let q := fun (X Y : Matrix (Fin 3) (Fin 3) ℂ) => (isotropicState α * (X ⊗ₖ Y)).trace.re
  show ℝ from -(q E 1) - q 1 F + q E F + q E F' + q E' F - q E' F'

/-- For rank-one effects, the qutrit white-noise value of the
first CH probability table is exactly minus four ninths. -/
theorem chValue_whiteNoise (E E' F F' : Matrix (Fin 3) (Fin 3) ℂ)
    (he : E.trace = 1) (he' : E'.trace = 1) (hf : F.trace = 1) (hf' : F'.trace = 1) :
    chValue 0 E E' F F' = -4 / 9 := by
  simp only [chValue, joint_isotropic, he, he', hf, hf', Matrix.trace_one, Fintype.card_fin]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.div_re]

/-- The white-noise contribution of the outcome-relabelled probability
table is the distinct value minus five ninths. -/
theorem relabelled_whiteNoise (E E' F F' : Matrix (Fin 3) (Fin 3) ℂ)
    (he : E.trace = 1) (he' : E'.trace = 1) (hf : F.trace = 1) (hf' : F'.trace = 1) :
    let q := fun (X Y : Matrix (Fin 3) (Fin 3) ℂ) => (isotropicState 0 * (X ⊗ₖ Y)).trace.re
    q E' 1 + q 1 F' + q E F - q E F' - q E' F - q E' F' - 1 = -5 / 9 := by
  dsimp only
  simp only [joint_isotropic, he, he', hf, hf', Matrix.trace_one, Fintype.card_fin]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.div_re]

/-- The fixed-measurement Bell value interpolates exactly between the
white-noise and maximally-entangled endpoint values. -/
theorem chValue_affine (α : ℝ) (E E' F F' : Matrix (Fin 3) (Fin 3) ℂ) :
    chValue α E E' F F' = (1 - α) * chValue 0 E E' F F' + α * chValue 1 E E' F F' := by
  have ha : isotropicState (I := Fin 3) α =
      ((1 - α : ℝ) : ℂ) • isotropicState 0 + (α : ℂ) • isotropicState 1 := by
    simp only [isotropicState, sub_zero, Complex.ofReal_zero, zero_smul, add_zero, sub_self,
      zero_div, zero_add, Complex.ofReal_one, one_smul, smul_smul]
    congr 1
    push_cast
    ring_nf
  simp only [chValue, ha, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring_nf

end QatlibQuantumEntanglement.Papers.IsotropBell05
