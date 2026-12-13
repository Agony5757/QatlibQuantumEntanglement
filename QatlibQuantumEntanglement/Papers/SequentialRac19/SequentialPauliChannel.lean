module

public import QatlibQuantumEntanglement.Papers.SeqNetwork22.WeakObserverBlocks
import Mathlib.Tactic.Module

/-!
# The averaged ideal sequential random-access instrument

ArXiv:1905.06726v2, the ideal Lüders realization for Eqs. (10)–(11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SequentialRac19

open Matrix
open QatlibQuantumEntanglement.Papers.SeqNetwork22 (kraus channel_block_formula coherence_factor)

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Op (I : Type*) := Matrix I I ℂ

/-- The two spectral half-projectors associated to an ideal sign observable. -/
noncomputable def plus (S : Op I) : Op I := (1/2 : ℝ) • (1+S)
noncomputable def minus (S : Op I) : Op I := (1/2 : ℝ) • (1-S)

/-- The effective operation on an observable when the weak outcome is ignored. -/
noncomputable def channel (c : ℝ) (S O : Op I) : Op I :=
  ((1+c)/2 : ℝ) • O + ((1-c)/2 : ℝ) • (S*O*S)

/-- The two actual Lüders branches give the stated channel with the
source's square-root coherence. -/
theorem luders_channel (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (S O : Op I) :
    let r := Real.sqrt ((1+η)/2)
    let s := Real.sqrt ((1-η)/2)
    kraus r s (plus S) (minus S) * O * kraus r s (plus S) (minus S) +
      kraus s r (plus S) (minus S) * O * kraus s r (plus S) (minus S) =
        channel (Real.sqrt (1-η^2)) S O := by
  have hl : -1 ≤ η := by linarith
  dsimp only
  rw [channel_block_formula η hl hη₁, coherence_factor η hl hη₁]
  simp only [channel, plus, minus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, one_mul, mul_one, smul_smul,
    smul_add, smul_sub]
  module

/-- Averaging the two ideal anticommuting settings attenuates each
tested plane direction by the same factor. -/
theorem average_plane (c : ℝ) (X Z : Op I) (hX : X*X = 1) (hZ : Z*Z = 1)
    (h : X*Z = -(Z*X)) :
    ((1/2 : ℝ) • (channel c X X + channel c Z X) = ((1+c)/2 : ℝ) • X) ∧
    ((1/2 : ℝ) • (channel c X Z + channel c Z Z) = ((1+c)/2 : ℝ) • Z) := by
  have hZX : Z*X = -(X*Z) := by rw [h, neg_neg]
  have hx : X*Z*X = -Z := by rw [h, Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_one]
  have hz : Z*X*Z = -X := by rw [hZX, Matrix.neg_mul, Matrix.mul_assoc, hZ, Matrix.mul_one]
  constructor
  · simp only [channel, hX, one_mul, hz, smul_add, smul_smul, smul_neg]
    module
  · simp only [channel, hZ, one_mul, hx, smul_add, smul_smul, smul_neg]
    module

end QatlibQuantumEntanglement.Papers.SequentialRac19
