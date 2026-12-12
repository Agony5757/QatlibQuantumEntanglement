module

public import QatlibQuantumEntanglement.Papers.SymWit09.Realignment
public import Mathlib.Analysis.Matrix.PosDef

/-!
# A single correlation for symmetric-support states

Observation 2 of [TothGuhne2009] relates one same-observable correlation
to the first-factor partial transpose. The symmetric-support equation
makes the partial transpose preserve the real subspace of vectorized
Hermitian observables.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymWit09

open Matrix
open scoped Kronecker ComplexOrder

variable {ι : Type*} [Fintype ι]

private def transposeTracePair : ((ι × ι) × (ι × ι)) ≃ ((ι × ι) × (ι × ι)) where
  toFun p := ((p.2.1, p.1.1), (p.1.2, p.2.2))
  invFun p := ((p.1.2, p.2.1), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correlation of the same observable on both systems is the
quadratic form of the first-factor partial transpose on its transposed vectorization. -/
theorem trace_same_observable_eq_quadratic
    (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    let v : ι × ι → ℂ := fun p => A p.2 p.1
    (ρ * (A ⊗ₖ A)).trace = star v ⬝ᵥ (partialTransposeFirst ρ *ᵥ v) := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, partialTransposeFirst, Matrix.of_apply]
  have hstar (p : ι × ι) : star (A p.2 p.1) = A p.1 p.2 :=
    congrFun (congrFun hA.eq p.1) p.2
  simp only [hstar]
  calc
    _ = ∑ z : (ι × ι) × (ι × ι), ρ z.1 z.2 * (A z.2.1 z.1.1 * A z.2.2 z.1.2) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ z : (ι × ι) × (ι × ι),
        A z.1.1 z.1.2 * (ρ (z.2.1, z.1.2) (z.1.1, z.2.2) * A z.2.2 z.2.1) := by
      apply Fintype.sum_equiv transposeTracePair
      intro ⟨p, q⟩
      change ρ p q * (A q.1 p.1 * A q.2 p.2) =
        A q.1 p.1 * (ρ p.swap q * A q.2 p.2)
      rw [hρ]
      ring
    _ = _ := Fintype.sum_prod_type _

omit [Fintype ι] in
private theorem partialTranspose_hermitian (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hρ : ρ.IsHermitian) : (partialTransposeFirst ρ).IsHermitian :=
  Matrix.IsHermitian.ext fun p q =>
    congrFun (congrFun hρ.eq (q.1, p.2)) (p.1, q.2)

private def adjointVector (v : ι × ι → ℂ) (p : ι × ι) : ℂ := star (v p.swap)

omit [Fintype ι] in
private theorem pt_swap (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (p q : ι × ι) :
    partialTransposeFirst ρ p q.swap = star (partialTransposeFirst ρ p.swap q) := by
  change ρ (q.2, p.2) (p.1, q.1) = star (ρ (q.1, p.1) (p.2, q.2))
  rw [show star (ρ (q.1, p.1) (p.2, q.2)) = ρ (p.2, q.2) (q.1, p.1) from
    congrFun (congrFun hHerm.eq (p.2, q.2)) (q.1, p.1)]
  have hCol (x y : ι × ι) : ρ x y.swap = ρ x y := by
    have hxy : ρ x y.swap = star (ρ y.swap x) :=
      (congrFun (congrFun hHerm.eq x) y.swap).symm
    rw [hxy, hρ]
    exact congrFun (congrFun hHerm.eq x) y
  exact (hCol (q.2, p.2) (q.1, p.1)).trans (hρ (p.2, q.2) (q.1, p.1))

private theorem pt_mulVec_adjoint (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (v : ι × ι → ℂ) :
    partialTransposeFirst ρ *ᵥ adjointVector v =
      adjointVector (partialTransposeFirst ρ *ᵥ v) := by
  funext p
  simp only [adjointVector, Matrix.mulVec, dotProduct, star_sum, star_mul]
  exact Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun q => by
    change partialTransposeFirst ρ p q * star (v q.swap) =
      star (v q.swap) * star (partialTransposeFirst ρ p.swap q.swap)
    rw [mul_comm (star (v q.swap))]
    congr 1
    simpa only [Prod.swap_swap] using pt_swap ρ hHerm hρ p q.swap

/-- A symmetric-support Hermitian state with negative partial transpose has
a Hermitian observable with a strictly negative same-observable correlation.
Conversely a strictly negative correlation proves failure of PPT. -/
theorem exists_negative_correlation_iff [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) :
    (∃ A : Matrix ι ι ℂ, A.IsHermitian ∧ (ρ * (A ⊗ₖ A)).trace.re < 0) ↔
      ¬ (partialTransposeFirst ρ).PosSemidef := by
  constructor
  · rintro ⟨A, hA, hneg⟩ hPos
    rw [trace_same_observable_eq_quadratic ρ hρ A hA] at hneg
    exact (not_lt_of_ge (hPos.re_dotProduct_nonneg fun p => A p.2 p.1)) hneg
  · intro hNot
    let M := partialTransposeFirst ρ
    have hM : M.IsHermitian := partialTranspose_hermitian ρ hHerm
    have hE : ∃ i, hM.eigenvalues i < 0 := by
      by_contra! h
      exact hNot (hM.posSemidef_iff_eigenvalues_nonneg.mpr h)
    obtain ⟨i, hi⟩ := hE
    let eig : ℝ := hM.eigenvalues i
    let x : ι × ι → ℂ := hM.eigenvectorBasis i
    have hx : M *ᵥ x = (eig : ℂ) • x := hM.mulVec_eigenvectorBasis i
    have hx0 : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero i)
    have hCx : M *ᵥ adjointVector x = (eig : ℂ) • adjointVector x := by
      change partialTransposeFirst ρ *ᵥ adjointVector x = _
      rw [pt_mulVec_adjoint ρ hHerm hρ, ← show M = partialTransposeFirst ρ from rfl, hx]
      funext p
      simp [adjointVector, Pi.smul_apply, smul_eq_mul]
    have hFixedEigen : ∃ v : ι × ι → ℂ,
        v ≠ 0 ∧ adjointVector v = v ∧ M *ᵥ v = (eig : ℂ) • v := by
      by_cases hzero : x + adjointVector x = 0
      · have hneg : adjointVector x = -x := eq_neg_of_add_eq_zero_right hzero
        refine ⟨Complex.I • x, smul_ne_zero Complex.I_ne_zero hx0, ?_, ?_⟩
        · funext p
          have hnegp := congrFun hneg p
          change star (Complex.I * x p.swap) = Complex.I * x p
          rw [star_mul, show star Complex.I = -Complex.I from Complex.conj_I, mul_comm]
          change (-Complex.I) * adjointVector x p = Complex.I * x p
          rw [hnegp]
          simp
        · rw [Matrix.mulVec_smul, hx, smul_comm]
      · refine ⟨x + adjointVector x, hzero, ?_, ?_⟩
        · funext p
          change star (x p.swap + star (x p.swap.swap)) = x p + star (x p.swap)
          simp [add_comm]
        · rw [Matrix.mulVec_add, hx, hCx, smul_add]
    obtain ⟨v, hv0, hv, hMv⟩ := hFixedEigen
    let A : Matrix ι ι ℂ := Matrix.of fun i j => v (j, i)
    have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => congrFun hv (j, i)
    refine ⟨A, hA, ?_⟩
    rw [trace_same_observable_eq_quadratic ρ hρ A hA]
    change (star v ⬝ᵥ (M *ᵥ v)).re < 0
    rw [hMv, dotProduct_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_neg_of_neg_of_pos hi
    have hvsum : (star v ⬝ᵥ v).re = ∑ q, Complex.normSq (v q) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm, show star (v q) = (starRingEnd ℂ) (v q) from rfl, Complex.mul_conj,
        Complex.ofReal_re]
    rw [hvsum]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _) ⟨p, Finset.mem_univ _,
      Complex.normSq_pos.mpr hp⟩

/-- Observation 2's single-correlation test detects failure of PPT with
a Hermitian observable normalized by `Tr(A²) = 1`. -/
theorem exists_normalized_negative_correlation [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (hNot : ¬ (partialTransposeFirst ρ).PosSemidef) :
    ∃ A : Matrix ι ι ℂ, A.IsHermitian ∧ (A * A).trace = 1 ∧ (ρ * (A ⊗ₖ A)).trace.re < 0 := by
  obtain ⟨A, hA, hneg⟩ := (exists_negative_correlation_iff ρ hHerm hρ).mpr hNot
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hneg
  have hpos : (A * A).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self A
    rwa [hA.eq] at h
  have htrace0 : (A * A).trace ≠ 0 := by
    intro h
    have hh : A.conjTranspose * A = 0 := by
      rw [hA.eq]
      exact hpos.trace_eq_zero_iff.mp h
    exact hA0 (conjTranspose_mul_self_eq_zero.mp hh)
  have hnr := Complex.nonneg_iff.mp hpos.trace_nonneg
  let t : ℝ := (A * A).trace.re
  have ht : 0 < t := lt_of_le_of_ne hnr.1 fun h =>
    htrace0 (Complex.ext h.symm hnr.2.symm)
  have htr : (A * A).trace = (t : ℂ) := Complex.ext rfl hnr.2.symm
  let c : ℝ := (Real.sqrt t)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 ht)
  have hc2 : c * c * t = 1 := by
    unfold c
    rw [← mul_inv, Real.mul_self_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  refine ⟨(c : ℂ) • A, ?_, ?_, ?_⟩
  · change (((c : ℂ) • A).conjTranspose) = _
    rw [Matrix.conjTranspose_smul, hA.eq, show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, htr, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hc2, Complex.ofReal_one]
  · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (mul_pos hc hc) hneg

end QatlibQuantumEntanglement.Papers.SymWit09
