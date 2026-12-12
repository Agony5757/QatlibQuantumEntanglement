module

import QatlibQuantumEntanglement.Papers.AugBloch23.AugmentedCorrelation
import QatlibQuantumEntanglement.Papers.CoarseUpb18.Unextendibility
import QatlibQuantumEntanglement.Papers.EnhRealign20.CorrelationComparison
import QatlibQuantumEntanglement.Papers.EnhRealign20.CornerLimit
import QatlibQuantumEntanglement.Papers.MdiClose22.UniformNonlinear
import QatlibQuantumEntanglement.Papers.MultiBloch20.TripartiteBlock
import QatlibQuantumEntanglement.Papers.PptMregs05.GhzWBalance
import QatlibQuantumEntanglement.Papers.QutritWitness11.CirculantWitness
import QatlibQuantumEntanglement.Papers.SpaOptimal13.Optimality
import Mathlib.Tactic.NormNum

open Matrix
open QatlibQuantumEntanglement.Papers
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker Topology

example (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    MdiNonlin21.expectation 0 X = 0 :=
  MdiClose22.noisyProbability_eq_zero_of_reference_zero LinearMap.id LinearMap.id
    (fun _ _ => rfl) (IsSeparable.zero (κ := Fin 2) (n := Fin 2))
    (by
      change ((0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (1 : Matrix _ _ ℂ)).trace.re = 0
      rw [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]) X

example : 0 < SpaOptimal13.quadraticContribution 2 0 1 0 0 0 :=
  SpaOptimal13.quadraticContribution_pos (by norm_num) (by norm_num) (by norm_num)
    1 0 0 0 (by simp)

example : Real.sqrt ((2 : ℝ) ^ 2 + 4) * Real.sqrt ((3 : ℝ) ^ 2 + 9) = 6 + Real.sqrt 36 := by
  have h := AugBloch23.balanced_radius_bound (a := 2) (b := 3) (x := 4) (y := 9)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

example : PptMregs05.wState.traceRight 0 0 = (2 / 3 : ℂ) := by
  simp [PptMregs05.w_traceRight]

example : 1 < 1 / 9 + PptMregs05.wEntropy :=
  PptMregs05.entropy_comparisons.2

example :
    ¬ ∃ P Q : Matrix QutritWitness11.QutritPair QutritWitness11.QutritPair ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ QutritWitness11.circulantWitness 1 1 0 = P + partialTransposeRef Q := by
  rw [QutritWitness11.circulantWitness_decomposable_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example :
    (MultiBloch20.tripartiteBlock
      (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))).traceNorm ≤ 2 := by
  have h := MultiBloch20.tripartiteBlock_traceNorm_le
    (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
    (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ : Unit => (1 : ℝ))
    (fun _ => (1 : Matrix Unit Unit ℂ)) (fun _ => (1 : Matrix Unit Unit ℂ))
    (fun _ => (1 : Matrix Unit Unit ℂ)) (a := 1) (b := 1) (c := 1)
    (by simp) (by simp) (by simp) (by simp)
    (by simp [coefficientNorm_sq]) (by simp [coefficientNorm_sq]) (by simp [coefficientNorm])
  simpa only [Fintype.sum_unique, default, Complex.ofReal_one, one_smul, mul_one,
    one_add_one_eq_two, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h

example {w : ℝ} (hw : 0 < w) : 2 ≤ (w + 4 / w) / 2 := by
  have h := EnhRealign20.limitingWitness_scalar_min (a := 1) (b := 4) (by norm_num) (by norm_num)
  have hl := h.2 ⟨w, hw, rfl⟩
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [hs] using hl

example : Filter.Tendsto (fun r : ℝ => r ^ 2 * (1 - Real.sqrt (1 - 4 / r ^ 2)))
    Filter.atTop (𝓝 2) := by
  convert EnhRealign20.tilt_tendsto 2 using 1 <;> norm_num

example : CoarseUpb18.complement.rank = 7 ∧ ¬ IsSeparable CoarseUpb18.complement :=
  ⟨CoarseUpb18.complement_rank, CoarseUpb18.complement_entangled⟩
