module

public import QatlibQuantumEntanglement.Papers.SymWit09.Correlation

/-!
# Signed same-observable expansions

For the expansion in Eq. (13) of [TothGuhne2009], orthogonal local
observables let each coefficient be tested by one correlation. The
general weighted-square formula is also Eq. (23).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymWit09

open Matrix
open scoped Kronecker ComplexOrder

variable {ι K : Type*} [Fintype ι] [Fintype K]

/-- A signed tensor expansion using the same observable in both factors,
as in Eq. (13). -/
noncomputable def sameObservableExpansion (c : K → ℝ) (M : K → Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  ∑ k, (c k : ℂ) • (M k ⊗ₖ M k)

omit [Fintype K] in
private theorem trace_mul_hermitian_im_eq_zero (M A : Matrix ι ι ℂ)
    (hM : M.IsHermitian) (hA : A.IsHermitian) : (M * A).trace.im = 0 := by
  have h : star (M * A).trace = (M * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hA.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im h
  change -(M * A).trace.im = (M * A).trace.im at him
  linarith

/-- The correlation of a same-observable expansion is the coefficient-
weighted sum of squares of real local trace pairings, as in Eq. (23). -/
theorem sameObservableExpansion_correlation (c : K → ℝ) (M : K → Matrix ι ι ℂ)
    (hM : ∀ k, (M k).IsHermitian) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (sameObservableExpansion c M * (A ⊗ₖ A)).trace.re =
      ∑ k, c k * (M k * A).trace.re ^ 2 := by
  simp only [sameObservableExpansion, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re (↑(c k)), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, trace_mul_hermitian_im_eq_zero _ _ (hM k) hA, zero_mul, sub_zero, pow_two]

/-- In a symmetric-support Hermitian expansion with nonnegative
coefficients, all same-observable correlations are nonnegative, so the
first-factor partial transpose is positive semidefinite. -/
theorem sameObservableExpansion_ppt [DecidableEq ι]
    (c : K → ℝ) (M : K → Matrix ι ι ℂ)
    (hc : ∀ k, 0 ≤ c k) (hM : ∀ k, (M k).IsHermitian)
    (hρ : (sameObservableExpansion c M).IsHermitian)
    (hSym : ∀ p q, sameObservableExpansion c M p.swap q = sameObservableExpansion c M p q) :
    (partialTransposeFirst (sameObservableExpansion c M)).PosSemidef := by
  by_contra hNot
  obtain ⟨A, hA, hneg⟩ :=
    (exists_negative_correlation_iff _ hρ hSym).mpr hNot
  rw [sameObservableExpansion_correlation c M hM A hA] at hneg
  exact (not_lt_of_ge (Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (sq_nonneg _))) hneg

/-- Under the orthogonality in Eq. (13), the symmetric-support expansion
is PPT exactly when all its coefficients are nonnegative. -/
theorem sameObservableExpansion_ppt_iff [DecidableEq K] [DecidableEq ι]
    (c : K → ℝ) (M : K → Matrix ι ι ℂ) (hM : ∀ k, (M k).IsHermitian)
    (hOrth : ∀ j k, (M j * M k).trace = if j = k then 1 else 0)
    (hρ : (sameObservableExpansion c M).IsHermitian)
    (hSym : ∀ p q, sameObservableExpansion c M p.swap q = sameObservableExpansion c M p q) :
    (partialTransposeFirst (sameObservableExpansion c M)).PosSemidef ↔ ∀ k, 0 ≤ c k := by
  constructor
  · intro hP k
    have heval :
        (sameObservableExpansion c M * (M k ⊗ₖ M k)).trace.re = c k := by
      rw [sameObservableExpansion_correlation c M hM (M k) (hM k)]
      simp only [hOrth, apply_ite Complex.re, Complex.one_re, Complex.zero_re, apply_ite (· ^ 2),
        one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
    by_contra! hneg
    exact (exists_negative_correlation_iff _ hρ hSym).mp
      ⟨M k, hM k, heval.symm ▸ hneg⟩ hP
  · intro hc
    exact sameObservableExpansion_ppt c M hc hM hρ hSym

omit [Fintype ι] [Fintype K] in
private theorem sq_weighted_sum_le {J : Type*} [Fintype J]
    (p x : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * (x i) ^ 2 := by
  let m := ∑ i, p i * x i
  have hvariance : 0 ≤ ∑ i, p i * (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hexpand : (∑ i, p i * (x i - m) ^ 2) = (∑ i, p i * (x i) ^ 2) - m ^ 2 := by
    calc
      _ = ∑ i, (p i * (x i) ^ 2 - (p i * x i) * (2 * m) + p i * m ^ 2) := by
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum]
        change _ - m * (2 * m) + 1 * m ^ 2 = _
        ring
  linarith only [hexpand, hvariance]

/-- For nonnegative expansion coefficients, the score of an identical local
mixture is bounded by the largest score of its components. This gives the
convexity step used to reduce the optimization in Eq. (23) to pure states. -/
theorem exists_component_correlation_ge {J : Type*} [Fintype J] [Nonempty J]
    (c : K → ℝ) (M : K → Matrix ι ι ℂ) (ρ : J → Matrix ι ι ℂ) (p : J → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hM : ∀ k, (M k).IsHermitian)
    (hρ : ∀ j, (ρ j).IsHermitian) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    let ρavg := ∑ j, (p j : ℂ) • ρ j
    ∃ j, (sameObservableExpansion c M * (ρavg ⊗ₖ ρavg)).trace.re ≤
      (sameObservableExpansion c M * (ρ j ⊗ₖ ρ j)).trace.re := by
  classical
  dsimp only
  let ρavg := ∑ j, (p j : ℂ) • ρ j
  let F (σ : Matrix ι ι ℂ) := (sameObservableExpansion c M * (σ ⊗ₖ σ)).trace.re
  change ∃ j, F ρavg ≤ F (ρ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => F (ρ j)) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hAvg : ρavg.IsHermitian := by
    change ρavg.conjTranspose = ρavg
    have hStar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [ρavg, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      hStar, fun j => (hρ j).eq]
  have hlin (k : K) : (M k * ρavg).trace.re = ∑ i, p i * (M k * ρ i).trace.re := by
    simp only [ρavg, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  calc
    F ρavg = ∑ k, c k * (∑ i, p i * (M k * ρ i).trace.re) ^ 2 := by
      simpa only [F, hlin] using sameObservableExpansion_correlation c M hM ρavg hAvg
    _ ≤ ∑ k, c k * ∑ i, p i * (M k * ρ i).trace.re ^ 2 := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (sq_weighted_sum_le p _ hp hsum) (hc k)
    _ = ∑ i, p i * F (ρ i) := by
      simp only [F, fun i => sameObservableExpansion_correlation c M hM (ρ i) (hρ i),
        Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext k
      ring
    _ ≤ ∑ i, p i * F (ρ j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hp i)
    _ = F (ρ j) := by rw [← Finset.sum_mul, hsum, one_mul]

end QatlibQuantumEntanglement.Papers.SymWit09
