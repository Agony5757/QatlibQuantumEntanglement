module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Mathlib.Analysis.Matrix.Order

/-!
# Effective local outcomes and ideal Bell projections

The finite-dimensional measurement model expresses a separable source
as a mixture of effective product operators for arbitrary local outcomes.
Ideal maximally entangled outcome projections give the inverse-dimension
scaling of the trusted-input trace.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder Kronecker MatrixOrder

section ProductEffects

variable {ι κ I : Type*} [Fintype I]

/-- The unnormalized effective operator for the joint output of the joint measurement. -/
noncomputable def effective (p : I → ℝ) (A : I → Matrix ι ι ℂ)
    (B : I → Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ i, (p i : ℂ) • (A i ⊗ₖ B i)

/-- Positive local outcome operators give a separable effective operator. -/
theorem effective_separable
    (p : I → ℝ) (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    IsSeparable (effective p A B) := by
  simpa only [effective, Matrix.smul_kronecker] using
    isSeparable_sum_kronecker (fun i => (p i : ℂ) • A i) B
      (fun i => (hA i).smul (by exact_mod_cast hp i)) hB

variable {T : Type*} [Fintype T]

/-- The real expectation value of `W` in the supplied operator `ρ`. -/
noncomputable def expectation (ρ W : Matrix T T ℂ) : ℝ := (ρ * W).trace.re

/-- The joint probability in the effective-effect formula for local outcomes,
evaluated on the two transposed trusted input states. -/
theorem effective_product_expectation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : I → ℝ) (L : I → Matrix ι ι ℂ) (R : I → Matrix κ κ ℂ)
    (τ : Matrix ι ι ℂ) (ω : Matrix κ κ ℂ) :
    expectation (effective p L R) (τ.transpose ⊗ₖ ω.transpose) =
      ∑ i, p i * ((L i * τ.transpose).trace * (R i * ω.transpose).trace).re := by
  unfold expectation effective
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re (↑(p i)), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The trace adjoint of uniform input noise preserves the separable cone
provided it sends each positive product effect into that cone. -/
theorem adjoint_separable_of_product_positive
    (Ψ : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ)
    (hΨ : ∀ P : Matrix ι ι ℂ, ∀ Q : Matrix κ κ ℂ,
      P.PosSemidef → Q.PosSemidef → IsSeparable (Ψ (P ⊗ₖ Q)))
    {E : Matrix (ι × κ) (ι × κ) ℂ} (hE : IsSeparable E) :
    IsSeparable (Ψ E) := by
  obtain ⟨n, P, Q, hP, hQ, rfl⟩ := hE
  rw [map_sum]
  exact IsSeparable.sum _ fun i _ => hΨ (P i) (Q i) (hP i) (hQ i)

end ProductEffects

variable {D E : ℕ}

/-- Transposed partial trace of the joint outcome effect multiplied by
the local share operator, for the observed outcome. The trusted input is the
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
is the effective product pairing. -/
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

/-- The matrix entries of the joint maximally entangled outcome
projection on a trusted input and an equally sized share. -/
noncomputable def bellOutcome (D : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (D : ℂ)⁻¹ else 0

private theorem sum_same_index {J R : Type*} [Fintype J] [DecidableEq J] [AddCommMonoid R]
    (f : J × J → R) :
    (∑ p, if p.1 = p.2 then f p else 0) = ∑ i, f (i, i) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_bell_support (f : (Fin D × Fin D) × (Fin E × Fin E) → ℂ) :
    (∑ p, if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then f p else 0) =
      ∑ p : Fin D × Fin E, f ((p.1, p.1), (p.2, p.2)) := by
  calc
    _ = ∑ p : Fin D × Fin D, ∑ q : Fin E × Fin E,
        if p.1 = p.2 ∧ q.1 = q.2 then f (p, q) else 0 := Fintype.sum_prod_type _
    _ = ∑ p : Fin D × Fin D,
        if p.1 = p.2 then ∑ q : Fin E × Fin E, if q.1 = q.2 then f (p, q) else 0 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2 <;> simp [h]
    _ = ∑ a : Fin D, ∑ b : Fin E, f ((a, a), (b, b)) := by
      rw [sum_same_index]
      simp_rw [sum_same_index]
    _ = _ := (Fintype.sum_prod_type
      (fun p : Fin D × Fin E => f ((p.1, p.1), (p.2, p.2)))).symm

private theorem bell_tensor_entry (p q : (Fin D × Fin D) × (Fin E × Fin E)) :
    (bellOutcome D ⊗ₖ bellOutcome E) p q =
      if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧ (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)
      then (D : ℂ)⁻¹ * (E : ℂ)⁻¹ else 0 := by
  by_cases h₁ : p.1.1 = p.1.2 <;> by_cases h₂ : p.2.1 = p.2.2 <;>
    by_cases h₃ : q.1.1 = q.1.2 <;> by_cases h₄ : q.2.1 = q.2.2 <;>
      simp [bellOutcome, h₁, h₂, h₃, h₄]

private theorem bell_trace_factor (τ : Operator D) (ν : Operator E)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    ((bellOutcome D ⊗ₖ bellOutcome E) * jointInput τ ρ ν).trace =
      ((D : ℂ)⁻¹ * (E : ℂ)⁻¹) * (ρ * (τ.transpose ⊗ₖ ν.transpose)).trace := by
  let c := (D : ℂ)⁻¹ * (E : ℂ)⁻¹
  let f p q := c * jointInput τ ρ ν q p
  let r (p : Fin D × Fin E) := ((p.1, p.1), (p.2, p.2))
  have hi p :
      (∑ q, if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧ (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)
        then f p q else 0) =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then ∑ q, f p (r q) else 0 := by
    by_cases h : p.1.1 = p.1.2 ∧ p.2.1 = p.2.2
    · simp only [h, true_and, ite_true]
      exact sum_bell_support _
    · simp [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, bell_tensor_entry, ite_mul, zero_mul]
  change (∑ p, ∑ q, if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∧
    (q.1.1 = q.1.2 ∧ q.2.1 = q.2.2) then f p q else 0) = _
  simp only [hi]
  rw [sum_bell_support]
  simp only [f, r, jointInput, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  dsimp [c]
  ring

/-- For ideal maximally entangled outcome projections, the joint
probability is the corresponding trusted-input expectation divided by
the product of the two local dimensions. The shared matrix is arbitrary. -/
theorem jointOutcomeProbability_bell (τ : Operator D) (ν : Operator E)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    jointOutcomeProbability (bellOutcome D) (bellOutcome E) τ ρ ν =
      expectation ρ (τ.transpose ⊗ₖ ν.transpose) / ((D : ℝ) * (E : ℝ)) := by
  rw [jointOutcomeProbability, bell_trace_factor]
  simp only [expectation, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm, ← mul_inv, div_eq_mul_inv]

/-- The ideal outcome is the projector onto the normalized vector
whose equal-index amplitudes are the inverse square root of dimension. -/
theorem bellOutcome_normalized_projector (D : ℕ) [NeZero D] :
    ∃ ψ : QState (Fin D × Fin D), Normalized ψ ∧ bellOutcome D = outerProduct ψ := by
  let t : ℝ := (Real.sqrt D)⁻¹
  let ψ (p : Fin D × Fin D) : ℂ := if p.1 = p.2 then (t : ℂ) else 0
  have ht : t * t = (D : ℝ)⁻¹ := by
    unfold t
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  refine ⟨ψ, ?_, ?_⟩
  · unfold Normalized
    have hψ p : ‖ψ p‖ ^ 2 = if p.1 = p.2 then (D : ℝ)⁻¹ else 0 := by
      by_cases hp : p.1 = p.2
      · simpa [ψ, hp, Complex.norm_real, sq_abs, pow_two] using ht
      · simp [ψ, hp]
    simp only [hψ]
    rw [sum_same_index]
    simp [nsmul_eq_mul, mul_inv_cancel₀ hD]
  · ext p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
    · simp only [bellOutcome, Matrix.of_apply, outerProduct_apply, hp, hq, and_self, ite_true,
        ψ, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ht, Complex.ofReal_inv, Complex.ofReal_natCast]
    all_goals simp [bellOutcome, outerProduct_apply, ψ, hp, hq]

end QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
