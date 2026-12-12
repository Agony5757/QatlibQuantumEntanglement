module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimization of the constrained witness score

Shen, Xu, Fei, Li-Jost and Li, arXiv:1803.11065v1,
§3, Lemmas 3.1–3.2 and Eqs. (7)–(11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Ultrafine18

open Matrix
open Filter

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Real trace expectation used for the constraint and the test. -/
noncomputable def expectation (T X : Matrix I I ℂ) : ℝ :=
  (T * X).trace.re

/-- Rotation of the test by the constraint. -/
noncomputable def rotatedTest (C L : Matrix I I ℂ) (α : ℝ) : Matrix I I ℂ :=
  (α : ℂ) • C + ((1 - α : ℝ) : ℂ) • L

omit [DecidableEq I] in
private theorem rotated_expectation (C L X : Matrix I I ℂ) (α : ℝ) :
    expectation (rotatedTest C L α) X =
      α * expectation C X + (1 - α) * expectation L X := by
  simp only [expectation, rotatedTest, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

omit [DecidableEq I] in
/-- On the constrained side of the state set, an attaining boundary optimizer
for the original test is also optimal for the rotated test when the latter
has an attaining boundary optimizer. -/
theorem rotated_maximum_at_boundary (C L : Matrix I I ℂ)
    (S : Set (Matrix I I ℂ)) (c α : ℝ) (hα : α < 1) {σ η : Matrix I I ℂ}
    (hσ : σ ∈ S) (hσc : expectation C σ = c) (hη : η ∈ S) (hηc : expectation C η = c)
    (hL : IsMaxOn (expectation L) {X ∈ S | expectation C X ≤ c} σ)
    (hN : IsMaxOn (expectation (rotatedTest C L α)) {X ∈ S | expectation C X ≤ c} η) :
    σ ∈ {X ∈ S | expectation C X ≤ c} ∧
    IsMaxOn (expectation (rotatedTest C L α)) {X ∈ S | expectation C X ≤ c} σ ∧
      expectation (rotatedTest C L α) σ = α * c + (1 - α) * expectation L σ := by
  have hLη := isMaxOn_iff.mp hL η ⟨hη, hηc.le⟩
  have hcompare := mul_le_mul_of_nonneg_left hLη (by linarith : 0 ≤ 1 - α)
  refine ⟨⟨hσ, hσc.le⟩, isMaxOn_iff.mpr ?_, by rw [rotated_expectation, hσc]⟩
  intro X hX
  refine (isMaxOn_iff.mp hN X hX).trans ?_
  rw [rotated_expectation, rotated_expectation, hηc, hσc]
  linarith

/-- The rotated witness with the boundary optimum substituted. -/
noncomputable def rotatedWitness (C L : Matrix I I ℂ) (c p α : ℝ) : Matrix I I ℂ :=
  ((α * c + (1 - α) * p : ℝ) : ℂ) • 1 - rotatedTest C L α

private theorem witness_expectation (C L X : Matrix I I ℂ) (c p α : ℝ)
    (hX : X.trace = 1) :
    expectation (rotatedWitness C L c p α) X =
      α * (c - expectation C X) + (1 - α) * (p - expectation L X) := by
  simp only [expectation, rotatedWitness, rotatedTest, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hX, mul_one, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul]
  ring

/-- The signed detection condition is monotone as the rotation decreases
below one on the constrained half-space. -/
theorem detection_mono (C L X : Matrix I I ℂ) (c p α₁ α₂ : ℝ)
    (hX : X.trace = 1) (hside : expectation C X ≤ c) (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < 1)
    (hneg : expectation (rotatedWitness C L c p α₂) X < 0) :
    expectation (rotatedWitness C L c p α₁) X < 0 := by
  rw [witness_expectation C L X c p α₂ hX] at hneg
  rw [witness_expectation C L X c p α₁ hX]
  have h₁ : α₁ < 1 := h₁₂.trans_lt h₂
  have hneg' := mul_neg_of_neg_of_pos hneg (sub_pos.mpr h₁)
  have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁₂) (sub_nonneg.mpr hside)
  have hres :
      (α₁ * (c - expectation C X) + (1 - α₁) * (p - expectation L X)) * (1 - α₂) < 0 := by
    linarith only [hneg', hprod]
  exact neg_of_mul_neg_left hres (sub_nonneg.mpr h₂.le)

/-- The expectation of the scaled witness converges as the rotation goes to
minus infinity. This is the scalar form of Eqs. (10)–(11). -/
theorem scaled_score_limit (C L X : Matrix I I ℂ) (c p : ℝ) (hX : X.trace = 1) :
    Tendsto (fun α : ℝ => (-α)⁻¹ * expectation (rotatedWitness C L c p α) X)
      atBot (nhds ((p - c) - (expectation L X - expectation C X))) := by
  have hInv : Tendsto (fun α : ℝ => α⁻¹) atBot (nhds (0 : ℝ)) := tendsto_inv_atBot_zero
  have hLim := (tendsto_const_nhds (x := (p - c) - (expectation L X - expectation C X))).sub
    (hInv.mul_const (p - expectation L X))
  rw [zero_mul, sub_zero] at hLim
  apply hLim.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
  rw [witness_expectation C L X c p α hX]
  field_simp [hα.ne]
  ring

end QatlibQuantumEntanglement.Papers.Ultrafine18
