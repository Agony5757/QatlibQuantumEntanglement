module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
# The generalized elegant Bell square decomposition

The finite operator decomposition and expectation inequality in arXiv:2408.11391v4,
§II.D, Eq. (7) and Appendix B, Eq. (B1).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ElegantBell24

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped Kronecker ComplexOrder

variable {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype K]

/-- The residual operator of a pair of effective local observables. -/
def residual (D : Matrix A A ℂ) (Y : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  D ⊗ₖ (1 : Matrix B B ℂ) - (1 : Matrix A A ℂ) ⊗ₖ Yᴴ

/-- The exact doubled square identity before imposing Hermiticity of
the sum of the Bell summands. -/
theorem residual_gram (D : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (residual D Y)ᴴ * residual D Y =
      (Dᴴ * D) ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ (Y * Yᴴ) -
      ((D ⊗ₖ Y) + (D ⊗ₖ Y)ᴴ) := by
  simp only [residual, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, sub_mul, mul_sub, ← mul_kronecker_mul, mul_one, one_mul]
  noncomm_ring

/-- The diagonal energy on the right side of the doubled Eq. (B1). -/
def energy (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ k, (((D k)ᴴ * D k) ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ (Y k * (Y k)ᴴ))

/-- The joint Bell operator with index comprising the outcome power
and Bob's measurement setting. -/
def bell (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ k, D k ⊗ₖ Y k

private theorem sum_residual_gram (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ)
    (hB : (bell D Y).IsHermitian) :
    (∑ k, (residual (D k) (Y k))ᴴ * residual (D k) (Y k)) =
      energy D Y - (bell D Y + bell D Y) := by
  have hsum : (∑ k, (D k ⊗ₖ Y k)ᴴ) = bell D Y := by
    rw [← conjTranspose_sum, ← bell, hB.eq]
  simp only [residual_gram, Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib (f := fun k => D k ⊗ₖ Y k), hsum]
  rfl

/-- For the Hermitian Bell expression, the gap in doubled Eq. (B1) is
a sum of Gram matrices and hence positive semidefinite. -/
theorem energy_sub_bell_posSemidef (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ)
    (hB : (bell D Y).IsHermitian) : (energy D Y - (bell D Y + bell D Y)).PosSemidef := by
  rw [← sum_residual_gram D Y hB]
  exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _

/-- A scalar decomposition condition yields the Tsirelson upper bound
on every positive, trace-one finite state. -/
theorem expectation_le_of_energy_eq (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ)
    (hB : (bell D Y).IsHermitian) (q : ℝ) (hE : energy D Y = (2 * (q : ℂ)) • 1)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (ρ * bell D Y).trace.re ≤ q := by
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ
    (energy_sub_bell_posSemidef D Y hB))).1
  rw [hE, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, ht, smul_eq_mul, mul_one] at h
  simp at h
  linarith

/-- A trace-one density annihilated by every residual attains the
scalar bound of the source's decomposition condition. -/
theorem expectation_eq_of_residual_annihilation
    (D : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ)
    (hB : (bell D Y).IsHermitian) (q : ℝ) (hE : energy D Y = (2 * (q : ℂ)) • 1)
    (ρ : Matrix (A × B) (A × B) ℂ) (ht : ρ.trace = 1)
    (hzero : ∀ k, residual (D k) (Y k) * ρ = 0) :
    (ρ * bell D Y).trace.re = q := by
  have hz : (energy D Y - (bell D Y + bell D Y)) * ρ = 0 := by
    rw [← sum_residual_gram D Y hB, Matrix.sum_mul]
    simp only [Matrix.mul_assoc, hzero, mul_zero, Finset.sum_const_zero]
  have h := congrArg (fun M : Matrix (A × B) (A × B) ℂ => M.trace.re) hz
  simp only [hE, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, one_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, ht, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.add_re, Matrix.trace_zero, Complex.zero_re] at h
  rw [Matrix.trace_mul_comm]
  simpa using (show (bell D Y * ρ).trace.re = q by
    simp at h
    linarith)

end QatlibQuantumEntanglement.Papers.ElegantBell24
