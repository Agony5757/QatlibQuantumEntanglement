module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import QatlibQuantumEntanglement.Papers.AffRealign23.AffinePositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Hilbert–Schmidt ball in the PPT state space

Szymański, Collins, Szarek and Życzkowski, arXiv:1611.01194v2, §4.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptHitRun16

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open QatlibQuantumEntanglement.Papers.AffRealign23
open scoped ComplexOrder

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
variable [DecidableEq A] [DecidableEq B]

/-- Squared Hilbert–Schmidt distance from the normalized identity on the
Hermitian trace-one affine space. -/
noncomputable def centeredTraceSquare (X : Matrix I I ℂ) : ℝ :=
  let C := X - (↑((Fintype.card I : ℝ)⁻¹) : ℂ) • 1
  (C * C).trace.re

/-- The radial statistic is the purity defect from the mixed state. -/
theorem centeredTraceSquare_eq (X : Matrix I I ℂ) (hd : 0 < Fintype.card I) (htr : X.trace = 1) :
    centeredTraceSquare X = (X * X).trace.re - (Fintype.card I : ℝ)⁻¹ := by
  let d : ℝ := Fintype.card I
  have hd₀ : 0 < d := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast hd
  change ((X - (↑d⁻¹ : ℂ) • 1) * (X - (↑d⁻¹ : ℂ) • 1)).trace.re = _
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, htr, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re, Complex.re_ofReal_mul]
  have hi : d⁻¹ * d = 1 := inv_mul_cancel₀ hd₀.ne'
  change (X * X).trace.re - d⁻¹ - (d⁻¹ - d⁻¹ * (d⁻¹ * d)) = _
  rw [hi, mul_one, sub_self, sub_zero]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem pt_hermitian {X : Matrix (A × B) (A × B) ℂ} (hX : X.IsHermitian) :
    (partialTransposeRef X).IsHermitian := by
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrFun (congrFun hX.eq (j,u)) (i,v)

omit [DecidableEq A] [DecidableEq B] in
private theorem pt_trace (X : Matrix (A × B) (A × B) ℂ) : (partialTransposeRef X).trace = X.trace :=
  rfl

/-- Partial transpose preserves the radial statistic of trace-one
Hermitian matrices, including the scale used in §4. -/
theorem centeredTraceSquare_partialTranspose (X : Matrix (A × B) (A × B) ℂ)
    (hd : 0 < Fintype.card (A × B)) (htr : X.trace = 1) :
    centeredTraceSquare (partialTransposeRef X) = centeredTraceSquare X := by
  rw [centeredTraceSquare_eq _ hd ((pt_trace X).trans htr), centeredTraceSquare_eq _ hd htr,
    trace_mul_partialTranspose]

/-- The entire stated inscribed ball is contained in the PPT state
space, in every finite bipartite dimension d at least two. -/
theorem ppt_of_centeredTraceSquare (X : Matrix (A × B) (A × B) ℂ)
    (hd : 2 ≤ Fintype.card (A × B)) (hX : X.IsHermitian) (htr : X.trace = 1)
    (hball : centeredTraceSquare X ≤
      ((Fintype.card (A × B) : ℝ) * (Fintype.card (A × B) - 1))⁻¹) :
    X.PosSemidef ∧ (partialTransposeRef X).PosSemidef := by
  let d : ℝ := Fintype.card (A × B)
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card (A × B) : ℝ)
    exact_mod_cast hd
  have hd₀ : 0 < d := by linarith
  have hd₁ : 0 < d - 1 := by linarith
  rw [centeredTraceSquare_eq _ (by omega) htr] at hball
  have hball' : (X * X).trace.re - d⁻¹ ≤ (d * (d - 1))⁻¹ := hball
  have hscale : (d - 1) * (d⁻¹ + (d * (d - 1))⁻¹) = 1 := by
    field_simp [hd₀.ne', hd₁.ne']
    ring
  have hpurity : (d - 1) * (X * X).trace.re ≤ 1 := by
    calc
      _ ≤ (d - 1) * (d⁻¹ + (d * (d - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith [hball']) hd₁.le
      _ = 1 := hscale
  have htrace : X.trace.re = 1 := by simp [htr]
  have hp : ((Fintype.card (A × B) : ℝ) - 1) * (X * X).trace.re ≤ X.trace.re ^ 2 := by
    rw [htrace, one_pow]
    exact hpurity
  refine ⟨posSemidef_of_trace_purity hX (by simp [htrace]) hp, ?_⟩
  apply posSemidef_of_trace_purity (pt_hermitian hX)
  · simp [pt_trace, htrace]
  · simpa only [pt_trace, trace_mul_partialTranspose] using hp


/-- A rank-one computational state attains the exterior radius
from the trace-one center. -/
theorem pure_centeredTraceSquare (i : I) (hd : 0 < Fintype.card I) :
    centeredTraceSquare (Matrix.single i i 1) = 1 - (Fintype.card I : ℝ)⁻¹ := by
  rw [centeredTraceSquare_eq _ hd (Matrix.trace_single_eq_same _ _), Matrix.single_mul_single_same,
    Matrix.trace_single_eq_same, one_mul, Complex.one_re]

/-- The center of the face orthogonal to one computational vector. -/
noncomputable def faceCenter (i : I) : Matrix I I ℂ :=
  (↑(((Fintype.card I : ℝ) - 1)⁻¹) : ℂ) • (1 - Matrix.single i i 1)

/-- The face center realizes the inner radius appearing in §4. -/
theorem faceCenter_centeredTraceSquare (i : I) (hd : 2 ≤ Fintype.card I) :
    centeredTraceSquare (faceCenter i) = ((Fintype.card I : ℝ) * (Fintype.card I - 1))⁻¹ := by
  let d : ℝ := Fintype.card I
  let P : Matrix I I ℂ := 1 - Matrix.single i i 1
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd₀ : d ≠ 0 := by linarith
  have hd₁ : d - 1 ≠ 0 := by linarith
  have hP : P * P = P := by
    simp [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same]
  have htrP : P.trace = (↑(d - 1) : ℂ) := by
    simp [P, d, Matrix.trace_sub]
  have htrace : (faceCenter i).trace = 1 := by
    change ((↑((d - 1)⁻¹) : ℂ) • P).trace = 1
    rw [Matrix.trace_smul, htrP, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd₁,
      Complex.ofReal_one]
  rw [centeredTraceSquare_eq _ (by omega) htrace]
  change (((↑((d - 1)⁻¹) : ℂ) • P) * ((↑((d - 1)⁻¹) : ℂ) • P)).trace.re - d⁻¹ = _
  rw [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, Matrix.trace_smul, htrP,
    smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (d - 1)⁻¹ * (d - 1)⁻¹ * (d - 1) - d⁻¹ = (d * (d - 1))⁻¹
  field_simp [hd₀, hd₁]
  ring

end QatlibQuantumEntanglement.Papers.PptHitRun16
