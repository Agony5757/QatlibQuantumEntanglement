module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.Payoff
public import Qatlib.Foundations.PureStateMath.BornBridge.PartialTraceCovariance
public import Mathlib.Analysis.Matrix.Order

/-!
# Effective operators from actual measurement outcomes

The partial trace in Eq. (4) yields positive effective operators for
arbitrary positive local outcomes, and reproduces the joint Born
probabilities on the separable input decomposition.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped ComplexOrder Kronecker MatrixOrder

variable {D E : ℕ}

/-- Transposed partial trace of the joint outcome effect multiplied by
the local share operator, as used in Eq. (4). The trusted input is the
first tensor factor. -/
noncomputable def localOutcomeEffect
    (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (σ : Operator E) : Operator D :=
  (PartialTrace (M * TensorGate (1 : Operator D) σ)).transpose

private theorem partialTrace_tensorRight_comm (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (σ : Operator E) :
    PartialTrace (TensorGate (1 : Operator D) σ * M) =
      PartialTrace (M * TensorGate (1 : Operator D) σ) := by
  ext i j
  have hl (a : Fin E) :
      (TensorGate (1 : Operator D) σ * M) (i, a) (j, a) =
        ∑ b, σ a b * M (i, b) (j, a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp [tensorGate_apply, Matrix.one_apply, ite_mul]
  have hr (a : Fin E) :
      (M * TensorGate (1 : Operator D) σ) (i, a) (j, a) =
        ∑ b, M (i, a) (j, b) * σ b a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp [tensorGate_apply, Matrix.one_apply, ite_mul, mul_ite]
  simp only [PartialTrace, hl, hr]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

/-- The effective operator for any positive local measurement outcome and
positive share is positive. -/
theorem localOutcomeEffect_posSemidef (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (σ : Operator E) (hM : M.PosSemidef) (hσ : σ.PosSemidef) :
    (localOutcomeEffect M σ).PosSemidef := by
  let T := TensorGate (1 : Operator D) (CFC.sqrt σ)
  have hroot : (CFC.sqrt σ).PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hT : Tᴴ = T := by
    simp [T, tensorGate_conjTranspose, hroot.isHermitian.eq]
  have hs : T * T = TensorGate (1 : Operator D) σ := by
    simp only [T, tensorGate_mul, mul_one]
    rw [← pow_two, CFC.sq_sqrt σ hσ.nonneg]
  have h : (T * M * T).PosSemidef := by
    simpa only [hT] using hM.mul_mul_conjTranspose_same T
  apply Matrix.PosSemidef.transpose
  rw [← hs, ← Matrix.mul_assoc, ← partialTrace_tensorRight_comm]
  exact partialTrace_posSemidef (by simpa only [Matrix.mul_assoc] using h)

/-- Taking a Born trace against a trusted input and the shared factor
equals pairing that input's transpose with the effective operator. -/
theorem localOutcomeEffect_trace (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (σ : Operator E) (τ : Operator D) :
    (localOutcomeEffect M σ * τ.transpose).trace = (M * TensorGate τ σ).trace := by
  rw [localOutcomeEffect, trace_transpose_mul, ← partialTrace_tensorLeft_mul D E τ,
    trace_partialTrace, Matrix.mul_assoc, tensorGate_mul, one_mul, mul_one]

/-- For a separable decomposition, the effective product formula is
the classical average of the two local Born traces for arbitrary
outcome operators. Local tensor factors put the trusted input first. -/
theorem arbitraryOutcome_product_probability {I : Type*} [Fintype I]
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (τ : Operator D) (ν : Operator E) :
    expectation (effective p (fun i => localOutcomeEffect M (σ i))
        (fun i => localOutcomeEffect N (ω i))) (τ.transpose ⊗ₖ ν.transpose) =
      ∑ i, p i * ((M * TensorGate τ (σ i)).trace * (N * TensorGate ν (ω i)).trace).re := by
  rw [effective_product_expectation]
  simp only [localOutcomeEffect_trace]

/-- Inputs and the shared state in measurement order: trusted input A,
share A, trusted input B, share B. -/
def jointInput (τ : Operator D) (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (ν : Operator E) :
    Matrix ((Fin D × Fin D) × (Fin E × Fin E)) ((Fin D × Fin D) × (Fin E × Fin E)) ℂ :=
  of fun x y => τ x.1.1 y.1.1 * ρ (x.1.2, x.2.2) (y.1.2, y.2.2) * ν x.2.1 y.2.1

/-- Joint Born trace for the two supplied outcome effects on a shared
state and two trusted inputs. -/
noncomputable def jointOutcomeProbability
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (τ : Operator D) (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (ν : Operator E) : ℝ :=
  ((M ⊗ₖ N) * jointInput τ ρ ν).trace.re

private theorem jointInput_separable {I : Type*} [Fintype I]
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (τ : Operator D) (ν : Operator E) :
    jointInput τ (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ν =
      ∑ i, (p i : ℂ) • (TensorGate τ (σ i) ⊗ₖ TensorGate ν (ω i)) := by
  ext ⟨⟨t, a⟩, ⟨u, b⟩⟩ ⟨⟨t', a'⟩, ⟨u', b'⟩⟩
  simp only [jointInput, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensorGate_apply, Matrix.kronecker_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For a separable input decomposition, the physical joint Born trace
is Eq. (4)'s effective product pairing. -/
theorem jointOutcomeProbability_eq_effective {I : Type*} [Fintype I]
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (τ : Operator D) (ν : Operator E) :
    jointOutcomeProbability M N τ (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ν =
      expectation (effective p (fun i => localOutcomeEffect M (σ i))
        (fun i => localOutcomeEffect N (ω i))) (τ.transpose ⊗ₖ ν.transpose) := by
  rw [arbitraryOutcome_product_probability, jointOutcomeProbability, jointInput_separable]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, trace_sum,
    trace_smul, Complex.re_sum, trace_kronecker, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The maximally mixed reference probability, multiplied by both local
dimensions, gives the real trace of the effective operator in Eq. (4). -/
theorem jointOutcomeProbability_reference_scale {I : Type*} [Fintype I]
    [NeZero D] [NeZero E]
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E) :
    (D : ℝ) * (E : ℝ) *
        jointOutcomeProbability M N ((D : ℂ)⁻¹ • (1 : Operator D))
          (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ((E : ℂ)⁻¹ • (1 : Operator E)) =
      (effective p (fun i => localOutcomeEffect M (σ i))
        (fun i => localOutcomeEffect N (ω i))).trace.re := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hE : (E : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne E
  rw [jointOutcomeProbability_eq_effective]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, expectation, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

end QatlibQuantumEntanglement.Papers.MdiNonlin21
