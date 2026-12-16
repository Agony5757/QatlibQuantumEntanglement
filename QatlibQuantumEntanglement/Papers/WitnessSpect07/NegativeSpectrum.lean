module

public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Restrictions on the negative spectrum of a Schmidt witness

arXiv:0711.1936v3, Theorem 1(ii) and Proposition 1. A negative
eigenvector lies above the Schmidt rank tested by the witness.
In spectral coordinates a nonnegative expectation with no component
in the positive subspace also has no component in the negative subspace.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitnessSpect07

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath

/-- Nonnegativity on the pure vectors of Schmidt rank at most
`k`, including their nonnormalized scalar multiples. -/
def SchmidtNonnegative {D E : ℕ} (k : ℕ)
    (W : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) : Prop :=
  ∀ ψ : QState (Fin D × Fin E), schmidtRank ψ ≤ k → 0 ≤ (star ψ ⬝ᵥ (W *ᵥ ψ)).re

/-- Proposition 1. Every nonzero eigenvector of a negative eigenvalue
has Schmidt rank greater than the tested rank. -/
theorem rank_gt_of_negative_eigenvector {D E k : ℕ}
    {W : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hW : SchmidtNonnegative k W)
    {ψ : QState (Fin D × Fin E)} (hψ : ψ ≠ 0) {lam : ℝ} (hneg : lam < 0)
    (hmul : W *ᵥ ψ = (lam : ℂ) • ψ) : k < schmidtRank ψ := by
  by_contra! hr
  have h := hW ψ hr
  have hnorm : star ψ ⬝ᵥ ψ = ((∑ i, Complex.normSq (ψ i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm]
      exact Complex.mul_conj _
  rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  have hsq : 0 < Complex.normSq (ψ i) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) fun hz => hi (Complex.normSq_eq_zero.mp hz.symm)
  have hsum : 0 < ∑ j, Complex.normSq (ψ j) :=
    hsq.trans_le (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (ψ j)) (Finset.mem_univ i))
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hneg hsum)

/-- The spectral-coordinate step of Theorem 1(ii). When a vector has
no positive-eigenvalue coefficients and its expectation is
nonnegative, all negative-eigenvalue coefficients vanish. -/
theorem negative_coordinate_eq_zero {I : Type*} [Fintype I]
    (eigenvalue : I → ℝ) (x : I → ℂ) (hpos : ∀ i, 0 < eigenvalue i → x i = 0)
    (hexp : 0 ≤ ∑ i, eigenvalue i * Complex.normSq (x i))
    (j : I) (hneg : eigenvalue j < 0) : x j = 0 := by
  have hterm (i : I) : eigenvalue i * Complex.normSq (x i) ≤ 0 := by
    by_cases hi : 0 < eigenvalue i
    · simp [hpos i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)
  have hsum : (∑ i, eigenvalue i * Complex.normSq (x i)) = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ => hterm i) hexp
  have hj := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hterm i)).mp hsum j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hneg.ne)

end QatlibQuantumEntanglement.Papers.WitnessSpect07
