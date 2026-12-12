module

public import QatlibQuantumEntanglement.Papers.SymWit09.Correlation

/-!
# Covariance of symmetric states

The centered-observable identity and the single-correlation criterion
give Observation 4 for any real-spanning local Hermitian family.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymWit09

open Matrix
open scoped Kronecker ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real correlation of two local observables. -/
noncomputable def correlation (ρ : Matrix (ι × ι) (ι × ι) ℂ) (A B : Matrix ι ι ℂ) : ℝ :=
  (ρ * (A ⊗ₖ B)).trace.re

/-- The connected correlation from Eq. (10). -/
noncomputable def covariance (ρ : Matrix (ι × ι) (ι × ι) ℂ) (A B : Matrix ι ι ℂ) : ℝ :=
  correlation ρ A B - correlation ρ A 1 * correlation ρ 1 B

omit [DecidableEq ι] in
private theorem correlation_swap (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hρ : ∀ p q, ρ p.swap q = ρ p q) (h : ρ.IsHermitian)
    (A B : Matrix ι ι ℂ) : correlation ρ A B = correlation ρ B A := by
  have hc (x y : ι × ι) : ρ x y.swap = ρ x y := by
    have hs z t : star (ρ t z) = ρ z t := congrFun (congrFun h.eq z) t
    rw [← hs x y.swap, hρ]
    exact hs x y
  unfold correlation
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  let f (p : (ι × ι) × (ι × ι)) :=
    ρ p.1 p.2 * (A p.2.1 p.1.1 * B p.2.2 p.1.2)
  let g (p : (ι × ι) × (ι × ι)) :=
    ρ p.1 p.2 * (B p.2.1 p.1.1 * A p.2.2 p.1.2)
  let swap := Equiv.prodComm ι ι
  calc
    _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ p, g p := by
      refine Fintype.sum_equiv (Equiv.prodCongr swap swap) f g ?_
      rintro ⟨p, q⟩
      change ρ p q * (A q.1 p.1 * B q.2 p.2) =
        ρ p.swap q.swap * (B q.2 p.2 * A q.1 p.1)
      rw [hρ, hc, mul_comm (B q.2 p.2)]
    _ = _ := Fintype.sum_prod_type g

omit [DecidableEq ι] in
private theorem correlation_add_left (ρ : Matrix (ι × ι) (ι × ι) ℂ) (A B C : Matrix ι ι ℂ) :
    correlation ρ (A + B) C = correlation ρ A C + correlation ρ B C := by
  simp [correlation, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add]

omit [DecidableEq ι] in
private theorem correlation_add_right (ρ : Matrix (ι × ι) (ι × ι) ℂ) (A B C : Matrix ι ι ℂ) :
    correlation ρ A (B + C) = correlation ρ A B + correlation ρ A C := by
  simp [correlation, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add]

omit [DecidableEq ι] in
private theorem correlation_smul_left (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (c : ℝ) (A B : Matrix ι ι ℂ) :
    correlation ρ ((c : ℂ) • A) B = c * correlation ρ A B := by
  simp [correlation, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]

omit [DecidableEq ι] in
private theorem correlation_smul_right (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (c : ℝ) (A B : Matrix ι ι ℂ) :
    correlation ρ A ((c : ℂ) • B) = c * correlation ρ A B := by
  simp [correlation, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]

/-- The covariance is the correlation of the observables centered on
their own marginals, as in the proof of Eq. (11). -/
theorem covariance_eq_centered (ρ : Matrix (ι × ι) (ι × ι) ℂ) (ht : ρ.trace = 1)
    (A B : Matrix ι ι ℂ) :
    covariance ρ A B =
      correlation ρ (A + ((-correlation ρ A 1 : ℝ) : ℂ) • 1)
        (B + ((-correlation ρ 1 B : ℝ) : ℂ) • 1) := by
  have hone : correlation ρ 1 1 = 1 := by simp [correlation, ht]
  simp only [covariance, correlation_add_left, correlation_add_right, correlation_smul_left,
    correlation_smul_right, hone]
  ring

/-- On symmetric support, nonnegative covariance for every Hermitian
observable is equivalent to positive partial transpose. -/
theorem covariances_nonneg_iff_ppt (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (ht : ρ.trace = 1) :
    (∀ A, A.IsHermitian → 0 ≤ covariance ρ A A) ↔ (partialTransposeFirst ρ).PosSemidef := by
  constructor
  · intro h
    by_contra hNot
    obtain ⟨A, hA, hneg⟩ := (exists_negative_correlation_iff ρ hHerm hρ).mpr hNot
    have hc := h A hA
    unfold covariance at hc
    rw [← correlation_swap ρ hρ hHerm A 1] at hc
    change correlation ρ A A < 0 at hneg
    nlinarith [sq_nonneg (correlation ρ A 1)]
  · intro h A hA
    rw [covariance_eq_centered ρ ht, ← correlation_swap ρ hρ hHerm A 1]
    let C := A + ((-correlation ρ A 1 : ℝ) : ℂ) • 1
    have hC : C.IsHermitian := hA.add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) Matrix.isHermitian_one)
    change 0 ≤ (ρ * (C ⊗ₖ C)).trace.re
    rw [trace_same_observable_eq_quadratic ρ hρ C hC]
    exact h.re_dotProduct_nonneg _

variable {S : Type*} [Fintype S]

/-- The real covariance matrix of a finite family of local observables. -/
noncomputable def observableCovariance (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (M : S → Matrix ι ι ℂ) : Matrix S S ℝ :=
  Matrix.of fun x y => covariance ρ (M x) (M y)

omit [DecidableEq ι] in
private theorem correlation_sum_left (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (A : S → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (x : S → ℝ) :
    correlation ρ (∑ i, (x i : ℂ) • A i) B = ∑ i, x i * correlation ρ (A i) B := by
  have he : (∑ i, (x i : ℂ) • A i) ⊗ₖ B = ∑ i, (x i : ℂ) • (A i ⊗ₖ B) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, mul_assoc]
  unfold correlation
  rw [he]
  simp [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum, Complex.mul_re]

omit [DecidableEq ι] in
private theorem correlation_sum_right (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (A : Matrix ι ι ℂ) (B : S → Matrix ι ι ℂ) (x : S → ℝ) :
    correlation ρ A (∑ i, (x i : ℂ) • B i) = ∑ i, x i * correlation ρ A (B i) := by
  have he : A ⊗ₖ (∑ i, (x i : ℂ) • B i) = ∑ i, (x i : ℂ) • (A ⊗ₖ B i) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
  unfold correlation
  rw [he]
  simp [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum, Complex.mul_re]

private theorem observableCovariance_quadratic (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (M : S → Matrix ι ι ℂ) (x : S → ℝ) :
    star x ⬝ᵥ (observableCovariance ρ M *ᵥ x) =
      covariance ρ (∑ i, (x i : ℂ) • M i) (∑ j, (x j : ℂ) • M j) := by
  simp only [observableCovariance, covariance, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Pi.star_apply, star_trivial, correlation_sum_left, correlation_sum_right]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [correlation_swap ρ hρ hHerm (M j) (M i)]
  ring

/-- Observation 4 for any real-spanning family of Hermitian observables.
The covariance matrix is positive semidefinite exactly when the first
partial transpose is positive semidefinite. -/
theorem observableCovariance_posSemidef_iff_ppt (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (ht : ρ.trace = 1)
    (M : S → Matrix ι ι ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hspan : ∀ A : Matrix ι ι ℂ, A.IsHermitian → ∃ x : S → ℝ, A = ∑ i, (x i : ℂ) • M i) :
    (observableCovariance ρ M).PosSemidef ↔ (partialTransposeFirst ρ).PosSemidef := by
  rw [← covariances_nonneg_iff_ppt ρ hHerm hρ ht]
  constructor
  · intro h A hA
    obtain ⟨x, rfl⟩ := hspan A hA
    rw [← observableCovariance_quadratic ρ hHerm hρ]
    exact h.dotProduct_mulVec_nonneg x
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      change covariance ρ (M j) (M i) = covariance ρ (M i) (M j)
      unfold covariance
      rw [correlation_swap ρ hρ hHerm (M j) (M i),
        ← correlation_swap ρ hρ hHerm (M i) 1, ← correlation_swap ρ hρ hHerm (M j) 1,
        mul_comm (correlation ρ (M j) 1)]
    · intro x
      rw [observableCovariance_quadratic ρ hHerm hρ]
      apply h
      exact isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.smul (Complex.conj_ofReal _) (hM i)

/-- The real correlation matrix for Hermitian local observables. -/
noncomputable def observableCorrelations (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (M : S → Matrix ι ι ℂ) : Matrix S S ℝ :=
  Matrix.of fun i j => correlation ρ (M i) (M j)

omit [DecidableEq ι] in
private theorem observableCorrelations_quadratic (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (M : S → Matrix ι ι ℂ) (x : S → ℝ) :
    star x ⬝ᵥ (observableCorrelations ρ M *ᵥ x) =
      correlation ρ (∑ i, (x i : ℂ) • M i) (∑ j, (x j : ℂ) • M j) := by
  simp only [observableCorrelations, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Pi.star_apply, star_trivial, correlation_sum_left, correlation_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [correlation_swap ρ hρ hHerm (M j) (M i)]
  ring

/-- The middle and last positivity conditions in Eq. (11) are
equivalent for any real-spanning Hermitian family. -/
theorem observableCorrelations_posSemidef_iff_ppt (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (M : S → Matrix ι ι ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hspan : ∀ A : Matrix ι ι ℂ, A.IsHermitian → ∃ x : S → ℝ, A = ∑ i, (x i : ℂ) • M i) :
    (observableCorrelations ρ M).PosSemidef ↔ (partialTransposeFirst ρ).PosSemidef := by
  constructor
  · intro h
    by_contra hNot
    obtain ⟨A, hA, hneg⟩ := (exists_negative_correlation_iff ρ hHerm hρ).mpr hNot
    obtain ⟨x, rfl⟩ := hspan A hA
    have hn := h.dotProduct_mulVec_nonneg x
    rw [observableCorrelations_quadratic ρ hHerm hρ] at hn
    exact (not_lt_of_ge hn) hneg
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      exact fun i j => correlation_swap ρ hρ hHerm (M j) (M i)
    · intro x
      rw [observableCorrelations_quadratic ρ hHerm hρ]
      let A : Matrix ι ι ℂ := ∑ i, (x i : ℂ) • M i
      have hA : A.IsHermitian :=
        isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.smul (Complex.conj_ofReal _) (hM i)
      change 0 ≤ (ρ * (A ⊗ₖ A)).trace.re
      rw [trace_same_observable_eq_quadratic ρ hρ A hA]
      exact h.re_dotProduct_nonneg _

/-- All three positive-semidefinite conditions in Eq. (11) coincide on
symmetric support for a trace-one state and a spanning Hermitian family. -/
theorem observableCovariance_posSemidef_iff_correlations (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (ht : ρ.trace = 1)
    (M : S → Matrix ι ι ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hspan : ∀ A : Matrix ι ι ℂ, A.IsHermitian → ∃ x : S → ℝ, A = ∑ i, (x i : ℂ) • M i) :
    (observableCovariance ρ M).PosSemidef ↔ (observableCorrelations ρ M).PosSemidef :=
  (observableCovariance_posSemidef_iff_ppt ρ hHerm hρ ht M hM hspan).trans
    (observableCorrelations_posSemidef_iff_ppt ρ hHerm hρ M hM hspan).symm

end QatlibQuantumEntanglement.Papers.SymWit09
