module

public import QatlibQuantumEntanglement.Papers.BlochSep25.PureSpectrum
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.LocalUnitaryDiscard

/-!
# Mixtures with a pure product state

A local determinant-one change of basis extends the determinant in
Eq. (55) and its separability consequence to arbitrary normalized
product kets in the two-projector family.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BlochSep25

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexConjugate ComplexOrder Kronecker

private theorem two_amplitudes_sum (a : QState (Fin 2)) (ha : Normalized a) :
    a 0 * conj (a 0) + a 1 * conj (a 1) = 1 := by
  have h : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 = 1 := by
    simpa only [Normalized, Fin.sum_univ_two] using ha
  have hc := congrArg Complex.ofReal h
  simpa only [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.ofReal_one] using hc

/-- The determinant-one local rotation which sends a normalized qubit
to the first computational basis vector. -/
noncomputable def firstKetRotation (a : QState (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (a 0), conj (a 1); -a 1, a 0]

private theorem firstKetRotation_unitary (a : QState (Fin 2)) (ha : Normalized a) :
    firstKetRotation a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstKetRotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      RCLike.star_def]
  all_goals first | linear_combination two_amplitudes_sum a ha | ring

private theorem firstKetRotation_det (a : QState (Fin 2)) (ha : Normalized a) :
    (firstKetRotation a).det = 1 := by
  simp [firstKetRotation, Matrix.det_fin_two]
  linear_combination two_amplitudes_sum a ha

private theorem firstKetRotation_ket (a : QState (Fin 2)) (ha : Normalized a) :
    ApplyGate (firstKetRotation a) a = Ket 0 := by
  funext i
  fin_cases i <;> simp [ApplyGate, Matrix.mulVec, dotProduct, firstKetRotation, Fin.sum_univ_two, ket_apply]
  all_goals first | linear_combination two_amplitudes_sum a ha | ring

private theorem firstKetRotation_concurrence (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2)) :
    pureConcurrence (ApplyGate (TensorGate (firstKetRotation a) (firstKetRotation b)) ψ) =
      pureConcurrence ψ := by
  let U := firstKetRotation a
  let V := firstKetRotation b
  have hmat : bipartiteMatrix (ApplyGate (TensorGate U V) ψ) =
      U * bipartiteMatrix ψ * V.transpose := by
    ext i j
    simp only [bipartiteMatrix, ApplyGate, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, tensorGate_apply, Matrix.transpose_apply]
    ring
  unfold pureConcurrence
  rw [hmat, det_mul, det_mul, det_transpose, firstKetRotation_det a ha, firstKetRotation_det b hb,
    one_mul, mul_one]

/-- Equation (49) before choosing a basis in which the product ket is
the first computational vector. -/
noncomputable def productKetMixture (p : ℝ) (a b : QState (Fin 2))
    (ψ : QState (Fin 2 × Fin 2)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (p : ℂ) • outerProduct (TensorState a b) + ((1 - p : ℝ) : ℂ) • outerProduct ψ

private theorem transport_projector {D E : ℕ}
    (U : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (ψ : QState (Fin D × Fin E)) :
    outerProduct (ApplyGate U ψ) = U * outerProduct ψ * Uᴴ := by
  ext i j
  exact outerProduct_applyGate_mul_conjTranspose U ψ i j

private theorem rotate_productKetMixture (p : ℝ) (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2)) :
    let W := TensorGate (firstKetRotation a) (firstKetRotation b)
    W * productKetMixture p a b ψ * Wᴴ = zeroKetMixture p (ApplyGate W ψ) := by
  dsimp only
  simp only [productKetMixture, zeroKetMixture, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← transport_projector]
  rw [applyGate_tensorGate, firstKetRotation_ket a ha, firstKetRotation_ket b hb, tensorState_ket_ket]

set_option maxHeartbeats 1500000 in
private theorem partialTranspose_tensor_conjugation
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    PartialTranspose (TensorGate U V * ρ * (TensorGate U V)ᴴ) =
      TensorGate U (V.map star) * PartialTranspose ρ * (TensorGate U (V.map star))ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    tensorGate_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul, star_star]
  ring

/-- Equation (55) for any normalized product ket in the two-projector
mixture. The entry in the last term is evaluated after the local
rotations sending the product ket to |00⟩. -/
theorem partialTranspose_productKetMixture_det (p : ℝ) (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2)) :
    let W := TensorGate (firstKetRotation a) (firstKetRotation b)
    let C := pureConcurrence ψ
    let Y := (1 - p) ^ 3 * C ^ 2 *
      ((1 - p) * C ^ 2 + 4 * p * ‖ApplyGate W ψ (1, 1)‖ ^ 2)
    (PartialTranspose (productKetMixture p a b ψ)).det = ((-Y / 16 : ℝ) : ℂ) := by
  dsimp only
  let U := firstKetRotation a
  let V := firstKetRotation b
  let W := TensorGate U V
  let Z := TensorGate U (V.map star)
  let R := productKetMixture p a b ψ
  have hZ : Z ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    tensorGate_unitary (firstKetRotation_unitary a ha)
      (Matrix.map_star_mem_unitaryGroup_iff.mpr (firstKetRotation_unitary b hb))
  have hz := Matrix.mem_unitaryGroup_iff.mp hZ
  rw [Matrix.star_eq_conjTranspose] at hz
  have hZdet : Z.det * Zᴴ.det = 1 := by rw [← det_mul, hz, det_one]
  calc
    (PartialTranspose R).det = (PartialTranspose (W * R * Wᴴ)).det := by
      rw [show PartialTranspose (W * R * Wᴴ) = Z * PartialTranspose R * Zᴴ from
        partialTranspose_tensor_conjugation U V R, det_mul, det_mul]
      rw [mul_comm Z.det _, mul_assoc, hZdet, mul_one]
    _ = _ := by
      rw [show W * R * Wᴴ = zeroKetMixture p (ApplyGate W ψ) from
        rotate_productKetMixture p a b ha hb ψ, partialTranspose_zeroKetMixture_det]
      rw [firstKetRotation_concurrence a b ha hb ψ]

/-- Negative determinant of the partial transpose certifies entanglement
for a two-qubit state. -/
theorem not_separable_of_negative_partialTranspose_det
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : (PartialTranspose ρ).det.re < 0) : ¬ IsSeparableState ρ := by
  intro hsep
  exact (not_lt_of_ge (Complex.nonneg_iff.mp
    (partialTranspose_posSemidef_of_isSeparableState _ hsep).det_nonneg).1) h

/-- The entangled member continues to certify entanglement when mixed
with any normalized pure product state with weight strictly below one. -/
theorem productKetMixture_not_separable (p : ℝ) (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2))
    (hp : 0 ≤ p) (hp1 : p < 1) (hC : 0 < pureConcurrence ψ) :
    ¬ IsSeparableState (productKetMixture p a b ψ) := by
  apply not_separable_of_negative_partialTranspose_det
  rw [partialTranspose_productKetMixture_det p a b ha hb ψ, Complex.ofReal_re]
  have hweight : 0 < 1 - p := sub_pos.mpr hp1
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply neg_lt_zero.mpr
  exact mul_pos (mul_pos (pow_pos hweight _) (pow_pos hC _))
    (add_pos_of_pos_of_nonneg (mul_pos hweight (pow_pos hC _))
      (mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)))

private theorem isProductState_of_concurrence_eq_zero
    (ψ : QState (Fin 2 × Fin 2)) (hC : pureConcurrence ψ = 0) : IsProductState ψ := by
  have hdet : (bipartiteMatrix ψ).det = 0 := by
    apply norm_eq_zero.mp
    unfold pureConcurrence at hC
    linarith
  rw [Matrix.det_fin_two] at hdet
  have h : ψ (0, 0) * ψ (1, 1) = ψ (0, 1) * ψ (1, 0) := sub_eq_zero.mp hdet
  by_cases h00 : ψ (0, 0) = 0
  · by_cases h01 : ψ (0, 1) = 0
    · refine ⟨![0, 1], ![ψ (1, 0), ψ (1, 1)], ?_⟩
      funext x
      rcases x with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h01]
    · have h10 : ψ (1, 0) = 0 := by
        have he : ψ (0, 1) * ψ (1, 0) = 0 := by simpa [h00] using h.symm
        exact (mul_eq_zero.mp he).resolve_left h01
      refine ⟨![1, ψ (1, 1) / ψ (0, 1)], ![0, ψ (0, 1)], ?_⟩
      funext x
      rcases x with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h01]
  · refine ⟨![1, ψ (1, 0) / ψ (0, 0)], ![ψ (0, 0), ψ (0, 1)], ?_⟩
    funext x
    rcases x with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h00]
    field_simp
    linear_combination h

private theorem isSeparableSub_scale {D E : ℕ}
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : IsSeparableSub ρ)
    (p : ℝ) (hp : 0 ≤ p) : IsSeparableSub ((p : ℂ) • ρ) := by
  obtain ⟨n, q, a, b, hq, ha, hb, rfl⟩ := hρ
  refine ⟨n, fun i => p * q i, a, b, fun i => mul_nonneg hp (hq i), ha, hb, ?_⟩
  simp only [Finset.smul_sum, smul_smul, Complex.ofReal_mul]

/-- Within Eq. (49)'s two-projector family, a mixture is separable
exactly when the pure-state weight is zero or its concurrence is zero. -/
theorem productKetMixture_separable_iff (p : ℝ) (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSeparableState (productKetMixture p a b ψ) ↔ p = 1 ∨ pureConcurrence ψ = 0 := by
  constructor
  · intro hs
    by_cases h : p = 1
    · exact Or.inl h
    · right
      by_contra hc
      have hc0 : 0 ≤ pureConcurrence ψ := mul_nonneg (by norm_num) (norm_nonneg _)
      exact productKetMixture_not_separable p a b ha hb ψ hp (lt_of_le_of_ne hp1 h)
        (lt_of_le_of_ne hc0 (Ne.symm hc)) hs
  · have hab := normalized_tensorState ha hb
    have hsep : IsSeparableState (outerProduct (TensorState a b)) :=
      (isSeparableState_outerProduct_iff_isProductState _ hab).mpr ⟨a, b, rfl⟩
    rintro (rfl | hc)
    · simpa [productKetMixture] using hsep
    · have hsepψ : IsSeparableState (outerProduct ψ) :=
        (isSeparableState_outerProduct_iff_isProductState ψ hψ).mpr
          (isProductState_of_concurrence_eq_zero ψ hc)
      have haSub := isSeparableSub_of_isSeparableMixed
        ((isSeparableState_iff_isSeparableMixed _).mp hsep)
      have hψSub := isSeparableSub_of_isSeparableMixed
        ((isSeparableState_iff_isSeparableMixed _).mp hsepψ)
      apply (isSeparableState_iff_isSeparableMixed _).mpr
      apply isSeparableMixed_of_isSeparableSub
      · exact isSeparableSub_add (isSeparableSub_scale _ haSub p hp)
          (isSeparableSub_scale _ hψSub (1 - p) (sub_nonneg.mpr hp1))
      · simp [productKetMixture, trace_add, trace_smul, (outerProduct_density hab).2,
          (outerProduct_density hψ).2]

/-- On the normalized two-projector family of Eq. (49), the sign of
the partial-transpose determinant is a complete entanglement test. -/
theorem productKetMixture_entangled_iff_negative_det (p : ℝ) (a b : QState (Fin 2))
    (ha : Normalized a) (hb : Normalized b) (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (¬ IsSeparableState (productKetMixture p a b ψ)) ↔
      (PartialTranspose (productKetMixture p a b ψ)).det.re < 0 := by
  refine ⟨?_, not_separable_of_negative_partialTranspose_det _⟩
  rw [productKetMixture_separable_iff p a b ha hb ψ hψ hp hp1]
  intro h
  have hw : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 fun he => h (Or.inl he))
  have hc0 : 0 ≤ pureConcurrence ψ := mul_nonneg (by norm_num) (norm_nonneg _)
  have hc : 0 < pureConcurrence ψ := lt_of_le_of_ne hc0 fun he => h (Or.inr he.symm)
  rw [partialTranspose_productKetMixture_det p a b ha hb ψ, Complex.ofReal_re]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply neg_lt_zero.mpr
  exact mul_pos (mul_pos (pow_pos hw _) (pow_pos hc _))
    (add_pos_of_pos_of_nonneg (mul_pos hw (pow_pos hc _))
      (mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)))

end QatlibQuantumEntanglement.Papers.BlochSep25
