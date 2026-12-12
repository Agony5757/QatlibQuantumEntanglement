module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing

/-!
# Nonpositive partial transpose for phase-noncommuting stabilizers

Makuta, Kuzaka and Augusiak, arXiv:2203.16902v2, §4, Theorem 5.
Unit expectation transfers each product stabilizer and its product to the
partially transposed state. The phase discrepancy then excludes a positive
partial transpose at the specified bipartition.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumEntanglement.Papers.StabilizerNpt22

open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unit expectation in a positive trace-one state implies that the unitary
acts as the identity on its range. -/
theorem mul_eq_self_of_trace_mul_eq_one {U ρ : Matrix I I ℂ}
    (hU : Uᴴ * U = 1) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (h : (U * ρ).trace = 1) : U * ρ = ρ := by
  have hstar : (Uᴴ * ρ).trace = 1 := by
    rw [Matrix.trace_mul_comm Uᴴ ρ, ← hρ.isHermitian.eq,
      ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, h, star_one]
  have hGram : (U - 1)ᴴ * (U - 1) = (1 - Uᴴ) + (1 - U) := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, hU]
    simp
    abel
  have hzero : (((U - 1)ᴴ * (U - 1)) * ρ).trace = 0 := by
    rw [hGram, add_mul, sub_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_sub, one_mul, ht, hstar, h]
    simp
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  change ρ = C * Cᴴ at hC
  let Z := (U - 1) * C
  have hZ : Z = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    calc
      (Zᴴ * Z).trace = (((U - 1)ᴴ * (U - 1)) * ρ).trace := by
        dsimp [Z]
        rw [hC, conjTranspose_mul, mul_assoc, Matrix.trace_mul_comm Cᴴ]
        congr 1
        noncomm_ring
      _ = 0 := hzero
  have hsub : (U - 1) * ρ = 0 := by
    rw [hC, ← mul_assoc, ← show Z = (U - 1) * C from rfl, hZ, zero_mul]
  rwa [sub_mul, one_mul, sub_eq_zero] at hsub


variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem transpose_unitary {U : Matrix I I ℂ} (hU : Uᴴ * U = 1) :
    (Uᵀ)ᴴ * Uᵀ = 1 := by
  rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
    mul_eq_one_comm.mp hU, transpose_one]

private theorem kronecker_unitary {U : Matrix A A ℂ} {V : Matrix B B ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem partialTransposeKronecker (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    partialTransposeRef (U ⊗ₖ V) = Uᵀ ⊗ₖ V := rfl

omit [DecidableEq A] [DecidableEq B] in
private theorem trace_partialTranspose (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTransposeRef ρ).trace = ρ.trace := rfl

/-- A trace-one operator fixed by two product unitaries whose reference
factors commute up to a nonidentity phase has a nonpositive partial transpose.
The argument applies to any state supported on the joint fixed space. -/
theorem not_ppt_of_locally_noncommuting_stabilizers
    {P Q : Matrix A A ℂ} {R S : Matrix B B ℂ}
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (hR : Rᴴ * R = 1) (hS : Sᴴ * S = 1)
    {c : ℂ} (hc : c ≠ 1) (hphase : P * Q = c • (Q * P))
    {ρ : Matrix (A × B) (A × B) ℂ} (ht : ρ.trace = 1)
    (hp : (P ⊗ₖ R) * ρ = ρ) (hq : (Q ⊗ₖ S) * ρ = ρ) :
    ¬ (partialTransposeRef ρ).PosSemidef := by
  intro hPpt
  let τ := partialTransposeRef ρ
  have ht' : τ.trace = 1 := (trace_partialTranspose ρ).trans ht
  have fixUnderTranspose (U : Matrix A A ℂ) (V : Matrix B B ℂ)
      (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hfix : (U ⊗ₖ V) * ρ = ρ) :
      (Uᵀ ⊗ₖ V) * τ = τ := by
    apply mul_eq_self_of_trace_mul_eq_one (kronecker_unitary (transpose_unitary hU) hV) hPpt ht'
    rw [← partialTransposeKronecker,
      trace_mul_partialTranspose, hfix, ht]
  have hp' := fixUnderTranspose P R hP hR hp
  have hq' := fixUnderTranspose Q S hQ hS hq
  have hPQ : (P * Q)ᴴ * (P * Q) = 1 := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc Pᴴ, hP, one_mul, hQ]
  have hRS : (R * S)ᴴ * (R * S) = 1 := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, hR, one_mul, hS]
  have hpq := fixUnderTranspose (P * Q) (R * S) hPQ hRS (by
    rw [mul_kronecker_mul, mul_assoc, hq, hp])
  have heq : ((P * Q)ᵀ ⊗ₖ (R * S)) * τ = c • τ := by
    rw [hphase, transpose_smul, transpose_mul, smul_kronecker, smul_mul_assoc,
      mul_kronecker_mul, mul_assoc, hq', hp']
  have hscale : τ = c • τ := hpq.symm.trans heq
  have htr := congrArg Matrix.trace hscale
  rw [Matrix.trace_smul, ht', smul_eq_mul, mul_one] at htr
  exact hc htr.symm

end QatlibQuantumEntanglement.Papers.StabilizerNpt22
