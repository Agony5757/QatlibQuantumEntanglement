module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional amplitudes of the ideal swapped measurement

ArXiv:1807.04956v2, §II Eq. (3), for two ideal maximally entangled sources.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SwapMeasure18

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The amplitude of an equal-index branch of a maximally entangled source. -/
noncomputable def pairAmplitude (a b : I) : ℂ :=
  if a = b then ((Real.sqrt (Fintype.card I))⁻¹ : ℝ) else 0

/-- The endpoint amplitude after the two middle coordinates are contracted
with the normalized measurement vector in the central laboratory. -/
noncomputable def conditioned (v : I × I → ℂ) (a c : I) : ℂ :=
  ∑ b : I × I, star (v b) * pairAmplitude a b.1 * pairAmplitude b.2 c

/-- For every measurement vector the conditional output is its
coordinatewise conjugate times the inverse local dimension. -/
theorem conditioned_eq (v : I × I → ℂ) (a c : I) :
    conditioned v a c = star (v (a,c)) * (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hcard : 0 ≤ (Fintype.card I : ℝ) := by positivity
  have hinv : ((Real.sqrt (Fintype.card I))⁻¹^2) = (Fintype.card I : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hcard]
  unfold conditioned
  rw [Finset.sum_eq_single (a,c)]
  · simp only [pairAmplitude, ite_true]
    rw [mul_assoc, ← Complex.ofReal_mul, ← pow_two, hinv]
  · intro b _ h
    by_cases ha : a = b.1
    · have hc : b.2 ≠ c := fun hb => h (Prod.ext ha.symm hb)
      simp [pairAmplitude, ha, hc]
    · simp [pairAmplitude, ha]
  · simp

/-- A normalized middle outcome has probability the inverse squared
dimension, independently of its measurement vector. -/
theorem conditioned_probability (v : I × I → ℂ)
    (hv : ∑ p, Complex.normSq (v p) = 1) :
    (∑ p : I × I, Complex.normSq (conditioned v p.1 p.2)) =
      ((Fintype.card I : ℝ)⁻¹) ^ 2 := by
  simp_rw [conditioned_eq, Prod.mk.eta, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
    Complex.normSq_ofReal]
  rw [← Finset.sum_mul, hv, one_mul, pow_two]

/-- Each unit Bell measurement vector has probability one quarter in the
two ideal dual-qubit source experiment. -/
theorem qubit_probability (v : Fin 2 × Fin 2 → ℂ)
    (hv : ∑ p, Complex.normSq (v p) = 1) :
    (∑ p : Fin 2 × Fin 2, Complex.normSq (conditioned v p.1 p.2)) = 1 / 4 := by
  rw [conditioned_probability v hv]
  norm_num

end QatlibQuantumEntanglement.Papers.SwapMeasure18
