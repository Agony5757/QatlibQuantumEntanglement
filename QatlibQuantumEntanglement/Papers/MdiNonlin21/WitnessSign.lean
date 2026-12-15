module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.Payoff
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Nonnegative nonlinear witness on separable states

The Eq. (2) quadratic correction is bounded by the weighted squared
overlaps in a product-state decomposition.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

variable {D E : ℕ}

/-- Parent witness in Eq. (2). -/
noncomputable def parentWitness (φ : QState (Fin D × Fin E)) :
    Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ :=
  PartialTranspose (outerProduct φ)

/-- The partial transpose of |φ⟩⟨ψ| used in the quadratic correction. -/
noncomputable def witnessSignal (φ ψ : QState (Fin D × Fin E)) :
    Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ :=
  PartialTranspose (vecMulVec φ (star ψ))

private def transposeSwap : ((Fin D × Fin E) × (Fin D × Fin E)) ≃
    ((Fin D × Fin E) × (Fin D × Fin E)) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem trace_mul_partialTranspose
    (A B : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    (A * PartialTranspose B).trace = (PartialTranspose A * B).trace := by
  let f : (Fin D × Fin E) × (Fin D × Fin E) → ℂ :=
    fun p => A p.1 p.2 * B (p.2.1, p.1.2) (p.1.1, p.2.2)
  change (∑ p, ∑ q, f (p, q)) = ∑ p, ∑ q, f (transposeSwap (p, q))
  rw [← Fintype.sum_prod_type f]
  calc
    ∑ x, f x = ∑ x, (f ∘ transposeSwap) x := (Equiv.sum_comp transposeSwap f).symm
    _ = _ := Fintype.sum_prod_type (f ∘ transposeSwap)

private theorem partialTranspose_productProjector (a : QState (Fin D)) (b : QState (Fin E)) :
    PartialTranspose (outerProduct (TensorState a b)) =
      outerProduct (TensorState a (star b)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [PartialTranspose, outerProduct_apply, tensorState_apply, map_mul,
    ← starRingEnd_apply]
  ring

private theorem outerProduct_vecMulVec {J : Type*} (v : QState J) :
    outerProduct v = vecMulVec v (star v) := by
  ext i j
  rfl

private theorem trace_projector_mul_cross {J : Type*} [Fintype J] (v φ ψ : QState J) :
    (outerProduct v * vecMulVec φ (star ψ)).trace = (star v ⬝ᵥ φ) * (star ψ ⬝ᵥ v) := by
  rw [outerProduct_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v (star ψ)]

private theorem trace_projector_mul_projector {J : Type*} [Fintype J] (v φ : QState J) :
    (outerProduct v * outerProduct φ).trace.re = Complex.normSq (star v ⬝ᵥ φ) := by
  rw [outerProduct_vecMulVec φ, trace_projector_mul_cross, star_dotProduct (v := φ) (w := v)]
  simp only [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem trace_product_hermitian_im {J : Type*} [Fintype J]
    (A B : Matrix J J ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  have him := congrArg Complex.im hconj
  change -(A * B).trace.im = (A * B).trace.im at him
  linarith

private theorem trace_signal_normSq {J : Type*} [Fintype J]
    (ρ H A X : Matrix J J ℂ) (hρ : ρ.IsHermitian) (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hX : X = H + Complex.I • A) :
    Complex.normSq (ρ * X).trace = expectation ρ H ^ 2 + expectation ρ A ^ 2 := by
  have hHi := trace_product_hermitian_im ρ H hρ hH
  have hAi := trace_product_hermitian_im ρ A hρ hA
  rw [hX, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]
  simp [expectation, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, smul_eq_mul,
    hHi, hAi, pow_two]

private theorem weighted_square_le {J : Type*} [Fintype J] (p x : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    (∑ j, p j * x j) ^ 2 ≤ ∑ j, p j * x j ^ 2 := by
  have hb := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun j => p j * x j) (f := fun j => p j * x j ^ 2) (g := p)
    (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (fun j _ => hp j)
    (fun j _ => by apply le_of_eq; ring)
  rw [ht, mul_one] at hb
  exact hb

private theorem weighted_normSq_le {J : Type*} [Fintype J] (p : J → ℝ) (z : J → ℂ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    Complex.normSq (∑ j, (p j : ℂ) * z j) ≤ ∑ j, p j * Complex.normSq (z j) := by
  have hre := weighted_square_le p (fun j => (z j).re) hp ht
  have him := weighted_square_le p (fun j => (z j).im) hp ht
  simpa [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    ← pow_two, mul_add, Finset.sum_add_distrib] using add_le_add hre him

/-- A normalized separable state has nonnegative Eq. (2) value whenever
s bounds the squared overlaps of ψ with normalized product states. -/
theorem functional_nonneg_of_separable
    (ρ H A : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (φ ψ : QState (Fin D × Fin E)) (s : ℝ) (hs : 0 < s)
    (hρ : IsSeparableState ρ) (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hX : witnessSignal φ ψ = H + Complex.I • A)
    (hψ : ∀ (a : QState (Fin D)) (b : QState (Fin E)),
      Normalized a → Normalized b → Complex.normSq (star ψ ⬝ᵥ TensorState a b) ≤ s) :
    0 ≤ functional s ρ (parentWitness φ) H A := by
  obtain ⟨n, p, a, b, hp, hsum, ha, hb, rfl⟩ := hρ
  let P (i : Fin n) := outerProduct (TensorState (a i) (b i))
  let v (i : Fin n) := TensorState (a i) (star (b i))
  let R := ∑ i, (p i : ℂ) • P i
  have hR : R.IsHermitian := by
    apply isSelfAdjoint_sum
    intro i _
    exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (outerProduct_isHermitian _)
  have htrace (X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
      (R * PartialTranspose X).trace = ∑ i, (p i : ℂ) * (outerProduct (v i) * X).trace := by
    simp only [R, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, P]
    simp only [trace_mul_partialTranspose, partialTranspose_productProjector, v]
  change 0 ≤ functional s R (parentWitness φ) H A
  unfold functional
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hs).mpr
  rw [← trace_signal_normSq R H A _ hR hH hA hX]
  unfold witnessSignal parentWitness expectation
  rw [htrace, htrace]
  simp only [trace_projector_mul_cross, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, trace_projector_mul_projector]
  refine (weighted_normSq_le p _ hp hsum).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hbi : Normalized (star (b i)) := by simpa [Normalized, Pi.star_apply] using hb i
  have hov := hψ (a i) (star (b i)) (ha i) hbi
  rw [Complex.normSq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hov (Complex.normSq_nonneg _)) (hp i)

end QatlibQuantumEntanglement.Papers.MdiNonlin21
