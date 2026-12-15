module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.Payoff
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance
public import Mathlib.Analysis.Matrix.Order
import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement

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

/-- The effective operator for any positive local measurement outcome and
positive share is positive. -/
theorem localOutcomeEffect_posSemidef (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (σ : Operator E) (hM : M.PosSemidef) (hσ : σ.PosSemidef) :
    (localOutcomeEffect M σ).PosSemidef := by
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.localOutcomeEffect_posSemidef M σ hM hσ

/-- Taking a Born trace against a trusted input and the shared factor
equals pairing that input's transpose with the effective operator. -/
theorem localOutcomeEffect_trace (M : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (σ : Operator E) (τ : Operator D) :
    (localOutcomeEffect M σ * τ.transpose).trace = (M * TensorGate τ σ).trace := by
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.localOutcomeEffect_trace M σ τ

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
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.jointOutcomeProbability_eq_effective M N p σ ω τ ν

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
