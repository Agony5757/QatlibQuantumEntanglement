module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.PseudoInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite covariance reduction and boundary complementarity

Shchukin and van Loock, arXiv:2412.09757v3, Eqs. (13), (19)–(20) and Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GaussGme24

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Lemma 1. Two positive matrices with vanishing trace pairing have
zero matrix product. -/
theorem trace_mul_eq_zero_iff_mul_eq_zero {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = 0 ↔ A * B = 0 := by
  constructor
  · intro hz
    let S := psqrt A
    let T := psqrt B
    have hS : Sᴴ = S := (isHermitian_psqrt hA).eq
    have hT : Tᴴ = T := (isHermitian_psqrt hB).eq
    have hs : S * S = A := psqrt_mul_psqrt hA
    have ht : T * T = B := psqrt_mul_psqrt hB
    have htrace : ((T * S)ᴴ * (T * S)).trace = (A * B).trace := by
      rw [Matrix.conjTranspose_mul, hS, hT, Matrix.mul_assoc, ← Matrix.mul_assoc T T S,
        ht, Matrix.trace_mul_cycle', ← Matrix.mul_assoc S S B, hs]
    have hTS := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (htrace.trans hz)
    have hST : S * T = 0 := by
      simpa only [Matrix.conjTranspose_mul, hS, hT, Matrix.conjTranspose_zero] using
        congrArg Matrix.conjTranspose hTS
    calc
      A * B = (S * S) * (T * T) := by rw [hs, ht]
      _ = S * (S * T) * T := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hST, mul_zero, zero_mul]
  · intro h
    simp [h]

/-- The nonzero positive complementary factor forces the first matrix to
be on the PSD boundary, with an actual zero eigenvalue. -/
theorem exists_zero_eigenvalue_of_zero_pairing {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hB0 : B ≠ 0) (ht : (A * B).trace = 0) :
    ∃ i, hA.isHermitian.eigenvalues i = 0 := by
  have hn : ¬ A.PosDef := by
    intro hpos
    exact (ne_of_gt (trace_mul_posDef_posSemidef hpos hB hB0)) ht
  rw [hA.isHermitian.posDef_iff_eigenvalues_pos] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, le_antisymm hi (hA.eigenvalues_nonneg i)⟩

omit [Fintype I] in
/-- The complex physicality matrix with first moments removed, in
grouped position and momentum coordinates. -/
noncomputable def physicalMatrix (A B C : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks A (C + (Complex.I / 2) • 1) (Cᵀ - (Complex.I / 2) • 1) B

omit [Fintype I] [DecidableEq I] in
private def reflection : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

private theorem reflect_transposed_physical (A B C : Matrix I I ℂ)
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    reflection * (physicalMatrix A B C)ᵀ * reflectionᴴ = physicalMatrix A B (-C) := by
  ext i j
  cases i <;> cases j <;>
    simp [physicalMatrix, reflection, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.one_apply, eq_comm, show ∀ i j, A j i = A i j from
        fun i j => congrFun (congrFun hA i) j, show ∀ i j, B j i = B i j from
        fun i j => congrFun (congrFun hB i) j] <;> ring

omit [Fintype I] in
private theorem physical_average (A B C : Matrix I I ℂ) :
    (1 / 2 : ℂ) • (physicalMatrix A B C + physicalMatrix A B (-C)) = physicalMatrix A B 0 := by
  ext i j
  cases i <;> cases j <;>
    simp [physicalMatrix, smul_eq_mul, Matrix.sub_apply] <;> ring

/-- The source reduction in Eq. (20). Removing the cross covariance
preserves positivity of the physicality matrix. -/
theorem reduced_physical_of_full (A B C : Matrix I I ℂ) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : (physicalMatrix A B C).PosSemidef) :
    (physicalMatrix A B 0).PosSemidef := by
  have hneg := h.transpose.mul_mul_conjTranspose_same reflection
  rw [reflect_transposed_physical A B C hA hB] at hneg
  have hp := (h.add hneg).smul (a := (1 / 2 : ℂ)) (by norm_num [Complex.nonneg_iff])
  rwa [physical_average] at hp

end QatlibQuantumEntanglement.Papers.GaussGme24
