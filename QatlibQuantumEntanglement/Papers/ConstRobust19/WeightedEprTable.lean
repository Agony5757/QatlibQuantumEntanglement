module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import QatlibQuantumEntanglement.Papers.ConstantSize23.MaxEntTraceReference
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite EPR correlation table for weighted CHSH

ArXiv:1911.01494v3, Definition 1.2 and the reference measurements
preceding Lemma 1.3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConstRobust19

open Matrix
open scoped Kronecker
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.FullBloch25 (observable)

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The sign of a binary outcome. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

/-- The source Alice measurement is Z at input zero and X at input one. -/
noncomputable def alice (x a : Bool) : Qubit :=
  (1/2 : ℂ) • (1 + (sign a : ℂ) • observable (if x then ![1,0,0] else ![0,0,1]))

/-- The source Bob measurement uses the two reflected real Bloch vectors
of the half-angle eigenstates. -/
noncomputable def bob (μ : ℝ) (y b : Bool) : Qubit :=
  (1/2 : ℂ) • (1 + (sign b : ℂ) • observable ![sign y * Real.sin μ, 0, Real.cos μ])

/-- The actual Bell-state Born table. -/
noncomputable def probability (μ : ℝ) (a b x y : Bool) : ℝ :=
  (maximallyEntangledProjector * (alice x a ⊗ₖ bob μ y b)).trace.re

/-- Each table entry is determined by the Z or signed X Bloch overlap. -/
theorem probability_eq (μ : ℝ) (a b x y : Bool) :
    probability μ a b x y = (1 + sign a * sign b *
      (if x then sign y * Real.sin μ else Real.cos μ)) / 4 := by
  have hsym : (bob μ y b)ᵀ = bob μ y b := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bob, observable] <;> ring
  have h := QatlibQuantumEntanglement.Papers.ConstantSize23.born_trace (alice x a) (bob μ y b)
  rw [hsym] at h
  rw [probability, h]
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [alice, bob, sign, observable, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.sub_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Every local outcome has the uniform marginal appearing in the source
reference correlation. -/
theorem uniform_margins (μ : ℝ) (a b x y : Bool) :
    (∑ b', probability μ a b' x y) = 1/2 ∧
      (∑ a', probability μ a' b x y) = 1/2 := by
  constructor
  · cases a <;> cases x <;> cases y <;> norm_num [probability_eq, sign] <;> ring
  · cases b <;> cases x <;> cases y <;> norm_num [probability_eq, sign] <;> ring

end QatlibQuantumEntanglement.Papers.ConstRobust19
