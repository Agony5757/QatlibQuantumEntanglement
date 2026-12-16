module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.Entanglement

/-!
# Normalization of separable effects
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.SeparableNormalization

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {D E : ℕ}

private theorem trace_nonneg_of_psd {J : Type*} [Fintype J] {X : Matrix J J ℂ}
    (hX : X.PosSemidef) : 0 ≤ X.trace :=
  Finset.sum_nonneg fun i _ => hX.diag_nonneg (i := i)

/-- The trace of a positive semidefinite matrix is real. -/
theorem trace_eq_real_of_psd {J : Type*} [Fintype J] {X : Matrix J J ℂ}
    (hX : X.PosSemidef) : (X.trace.re : ℂ) = X.trace := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp (trace_nonneg_of_psd hX)).2

private theorem exists_density_rescale [NeZero D] (X : Operator D) (hX : X.PosSemidef) :
    ∃ (p : ℝ) (Y : Operator D), 0 ≤ p ∧ IsDensityOperator Y ∧ X = (p : ℂ) • Y := by
  by_cases hz : X.trace = 0
  · have hzero := hX.trace_eq_zero_iff.mp hz
    exact ⟨0, outerProduct (Ket (0 : Fin D)), le_rfl,
      outerProduct_density (normalized_ket (0 : Fin D)), by simp [hzero]⟩
  · have hR := trace_eq_real_of_psd hX
    have hpos : 0 < X.trace.re := by
      have hge := (Complex.nonneg_iff.mp (trace_nonneg_of_psd hX)).1
      apply lt_of_le_of_ne hge
      intro h
      exact hz (hR.symm.trans (by simp [← h]))
    have hne : (X.trace.re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨X.trace.re, (X.trace.re : ℂ)⁻¹ • X, hpos.le, ⟨?_, ?_⟩, ?_⟩
    · apply hX.smul
      rw [← Complex.ofReal_inv, Complex.zero_le_real]
      exact inv_nonneg.mpr hpos.le
    · rw [trace_smul, smul_eq_mul]
      calc
        (X.trace.re : ℂ)⁻¹ * X.trace = (X.trace.re : ℂ)⁻¹ * (X.trace.re : ℂ) :=
          congrArg ((X.trace.re : ℂ)⁻¹ * ·) hR.symm
        _ = 1 := inv_mul_cancel₀ hne
    · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Normalizing a positive product-operator decomposition with trace one gives a separable state. -/
theorem separableState_of_trace_one [NeZero D] [NeZero E]
    {X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hX : IsSeparable X) (htr : X.trace = 1) :
    IsSeparableState X := by
  apply (isSeparableState_iff_isSeparableMixed X).mpr
  apply isSeparableMixed_of_isSeparableSub _ htr
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hX
  choose p U hp hU hAU using fun i => exists_density_rescale (A i) (hA i)
  choose q V hq hV hBV using fun i => exists_density_rescale (B i) (hB i)
  refine ⟨n, fun i => p i * q i, U, V, fun i => mul_nonneg (hp i) (hq i), hU, hV, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [hAU i, hBV i, Complex.ofReal_mul, ← smul_smul]
  simp only [TensorGate, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [smul_comm]

/-- Dividing a separable effect by its positive trace keeps it separable and gives trace one. -/
theorem condition_separable {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : IsSeparable X)
    {k : ℝ} (hk : 0 < k) (htrace : X.trace = (k : ℂ)) :
    IsSeparable ((k : ℂ)⁻¹ • X) ∧ (((k : ℂ)⁻¹ • X).trace = 1) := by
  constructor
  · obtain ⟨n, P, Q, hP, hQ, rfl⟩ := hX
    have hinv : 0 ≤ (k : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.zero_le_real]
      exact inv_nonneg.mpr hk.le
    refine ⟨n, fun i => (k : ℂ)⁻¹ • P i, Q, fun i => (hP i).smul hinv, hQ, ?_⟩
    simp [Finset.smul_sum, Matrix.smul_kronecker]
  · rw [trace_smul, htrace, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast hk.ne'

end QatlibQuantumEntanglement.Concepts.Separability.SeparableNormalization
