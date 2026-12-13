module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Bloch correlations of the even Bell state

The correlation matrix and same-great-circle CHSH value for
arXiv:2512.23550v1, Eq. (30) and §II.C.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullBloch25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.CausalChsh25
open scoped Kronecker

/-- Dichotomic Bloch observable at the supplied Cartesian direction. -/
noncomputable def observable (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a 2 : ℂ), (a 0 : ℂ) - Complex.I * (a 1 : ℂ);
     (a 0 : ℂ) + Complex.I * (a 1 : ℂ), -(a 2 : ℂ)]

/-- The Born correlation of two full Bloch observables on the source
even Bell state. -/
noncomputable def correlation (a b : Fin 3 → ℝ) : ℝ :=
  (maximallyEntangledProjector * (observable a ⊗ₖ observable b)).trace.re

/-- The correlation matrix of the even Bell projector has signs +,−,+
along the three Bloch axes. -/
theorem correlation_eq (a b : Fin 3 → ℝ) :
    correlation a b = a 0 * b 0 - a 1 * b 1 + a 2 * b 2 := by
  norm_num [correlation, maximallyEntangledProjector, observable, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, pureState,
    Matrix.vecMulVec_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, smul_eq_mul]
  ring

/-- The CHSH combination with the two polarizers per party. -/
noncomputable def score (a a' b b' : Fin 3 → ℝ) : ℝ :=
  correlation a b + correlation a b' + correlation a' b - correlation a' b'

/-- Using full unit-ball Bloch directions on the even Bell state
cannot exceed the Tsirelson CHSH bound. -/
theorem score_abs_bound (a a' b b' : Fin 3 → ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) (ha' : ∑ i, a' i ^ 2 ≤ 1)
    (hb : ∑ i, b i ^ 2 ≤ 1) (hb' : ∑ i, b' i ^ 2 ≤ 1) :
    |score a a' b b'| ≤ 2 * Real.sqrt 2 := by
  let raw (v : Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).symm v
  let reflected (v : Fin 3 → ℝ) := raw ![v 0, -v 1, v 2]
  have hRaw (v : Fin 3 → ℝ) (h : ∑ i, v i ^ 2 ≤ 1) : ‖raw v‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa [raw, EuclideanSpace.real_norm_sq_eq] using h
  have hRef (v : Fin 3 → ℝ) (h : ∑ i, v i ^ 2 ≤ 1) : ‖reflected v‖ ≤ 1 := by
    apply hRaw
    simpa [Fin.sum_univ_three] using (show v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 by simpa [Fin.sum_univ_three] using h)
  have hInner (v w : Fin 3 → ℝ) : inner ℝ (raw v) (reflected w) = correlation v w := by
    simp [raw, reflected, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, correlation_eq]
    ring
  have h := vector_tsirelson_bound (raw a) (raw a') (reflected b) (reflected b')
    (hRaw a ha) (hRaw a' ha') (hRef b hb) (hRef b' hb')
  rw [inner_add_right, inner_sub_right, hInner, hInner, hInner, hInner] at h
  simpa only [score, ← add_sub_assoc] using h

/-- Two planar detector bases on the same great circle reach the exact
upper value for the even Bell state. -/
theorem score_great_circle :
    score ![0,0,1] ![1,0,0]
      ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] ![-Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] =
      2 * Real.sqrt 2 := by
  simp only [score, correlation_eq]
  norm_num
  ring

end QatlibQuantumEntanglement.Papers.FullBloch25
