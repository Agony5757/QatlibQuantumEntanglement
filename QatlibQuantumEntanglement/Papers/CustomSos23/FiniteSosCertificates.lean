module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# Finite operator evaluation of formal sums of squares

Barizien, Sekatski, and Bancal, arXiv:2308.08601v2, §2.3.2, Eq. (43).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CustomSos23

open Matrix
open scoped ComplexOrder
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing

variable {I K : Type*} [Fintype I] [Fintype K]

/-- The finite evaluation of a sum of adjoint squares. -/
def squares (Q : K → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, (Q k)ᴴ * Q k

/-- Evaluation of the formal sum of squares gives a positive operator. -/
theorem squares_posSemidef (Q : K → Matrix I I ℂ) : (squares Q).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self (Q k)

/-- Its expectation is the sum of the individual square expectations. -/
theorem squares_trace (ρ : Matrix I I ℂ) (Q : K → Matrix I I ℂ) :
    (ρ * squares Q).trace.re = ∑ k, (ρ * ((Q k)ᴴ * Q k)).trace.re := by
  simp only [squares, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

variable [DecidableEq I]

/-- In each finite representation, an evaluated certificate
(C I-S=sum_k Q_k^*Q_k) proves the upper Bell value on any density. -/
theorem bound_of_certificate (ρ S : Matrix I I ℂ) (M : ℝ) (Q : K → Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (hn : ρ.trace = 1) (hQ : (M : ℂ) • 1 - S = squares Q) :
    (ρ * S).trace.re ≤ M := by
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ (squares_posSemidef Q))).1
  rw [← hQ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, hn, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h
  exact sub_nonneg.mp h

/-- When each evaluated residual annihilates the density, the same
certificate gives exact attainment of the finite Bell bound. -/
theorem equality_of_annihilation (ρ S : Matrix I I ℂ) (M : ℝ) (Q : K → Matrix I I ℂ)
    (hn : ρ.trace = 1) (hQ : (M : ℂ) • 1 - S = squares Q) (hz : ∀ k, Q k * ρ = 0) :
    (ρ * S).trace.re = M := by
  have ht : (ρ * squares Q).trace.re = 0 := by
    rw [squares_trace]
    have h (k : K) : (ρ * ((Q k)ᴴ * Q k)).trace.re = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hz, mul_zero, Matrix.trace_zero, Complex.zero_re]
    simp only [h, Finset.sum_const_zero]
  rw [← hQ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, hn, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at ht
  exact (sub_eq_zero.mp ht).symm

end QatlibQuantumEntanglement.Papers.CustomSos23
