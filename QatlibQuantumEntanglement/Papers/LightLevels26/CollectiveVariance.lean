module

public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite local variance bounds for collective light witnesses

Rosario and Bachelard, arXiv:2602.08180v1, Eqs. (10), (27)–(32)
and the separable-mixture argument in the supplemental material.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LightLevels26

open Matrix
open scoped Kronecker ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The variance as the second trace moment minus the squared first moment. -/
def variance (ρ O : Matrix A A ℂ) : ℂ :=
  (ρ * (O * O)).trace - (ρ * O).trace ^ 2

/-- The two-site product case of the additive local variance used in (28)–(30). -/
theorem variance_product_additive [DecidableEq A] [DecidableEq B]
    (ρ : Matrix A A ℂ) (σ : Matrix B B ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    variance (ρ ⊗ₖ σ) (M ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ N) =
      variance ρ M + variance σ N := by
  simp only [variance, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_add, Matrix.trace_kronecker, hρ, hσ,
    one_mul, mul_one]
  ring

/-- Mixing real expectation values adds a nonnegative contribution to the
average local variance, the scalar step used for the separable mixtures. -/
theorem weighted_variance_concave {S : Type*} [Fintype S]
    (w first second : S → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (∑ i, w i * (second i - first i ^ 2)) ≤
      (∑ i, w i * second i) - (∑ i, w i * first i) ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => w i * first i) (f := w) (g := fun i => w i * first i ^ 2)
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  simp only [hsum, one_mul] at hcs
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_le_sub_left hcs _

private theorem trace_product_im_zero (X O : Matrix A A ℂ) (hX : X.IsHermitian)
    (hO : O.IsHermitian) : (X * O).trace.im = 0 := by
  have h : star (X * O).trace = (X * O).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hO.eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im h
  simp [RCLike.star_def] at hi
  linarith

/-- Variance concavity on a finite mixture of Hermitian states,
for an actual Hermitian observable. -/
theorem variance_mixture_re_ge {S : Type*} [Fintype S]
    (w : S → ℝ) (X : S → Matrix A A ℂ) (O : Matrix A A ℂ)
    (hw : ∀ i, 0 ≤ w i) (hweights : ∑ i, w i = 1)
    (hX : ∀ i, (X i).IsHermitian) (hO : O.IsHermitian) :
    (∑ i, w i * (variance (X i) O).re) ≤
      (variance (∑ i, (w i : ℂ) • X i) O).re := by
  let first : S → ℝ := fun i => (X i * O).trace.re
  let second : S → ℝ := fun i => (X i * (O * O)).trace.re
  have hm (i : S) : (X i * O).trace = (first i : ℂ) :=
    Complex.ext rfl (trace_product_im_zero _ _ (hX i) hO)
  have hsep (i : S) : (variance (X i) O).re = second i - first i ^ 2 := by
    rw [variance, hm i, ← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re]
  have hfirst :
      (((∑ i, (w i : ℂ) • X i) * O).trace) = ((∑ i, w i * first i : ℝ) : ℂ) := by
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, hm,
      smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  have hsecond : (((∑ i, (w i : ℂ) • X i) * (O * O)).trace).re = ∑ i, w i * second i := by
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul, second]
  simp only [hsep]
  simp only [variance, hfirst, ← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re, hsecond]
  exact weighted_variance_concave w first second hw hweights

/-- The local operator completeness relation and purity bound give the
d−1 variance floor used in Eq. (32). -/
theorem local_variance_sum_ge_dim_sub_one [DecidableEq A] {K : Type*} [Fintype K]
    (ρ : Matrix A A ℂ) (hρ : ρ.trace = 1) (M : K → Matrix A A ℂ)
    (hcomplete : (∑ i, M i * M i) = (Fintype.card A : ℂ) • 1)
    (hpur : (∑ i, ((ρ * M i).trace ^ 2).re) ≤ 1) :
    (Fintype.card A : ℝ) - 1 ≤ ∑ i, (variance ρ (M i)).re := by
  simp only [variance, Complex.sub_re, Finset.sum_sub_distrib]
  have hsecond : (∑ i, (ρ * (M i * M i)).trace.re) = (Fintype.card A : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hcomplete,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, hρ, smul_eq_mul, mul_one]
    simp
  rw [hsecond]
  exact sub_le_sub_left hpur _

/-- A pair of local complete observable families gives the sum of the
two local variance floors on every normalized product input. -/
theorem two_site_variance_ge [DecidableEq A] [DecidableEq B] {K : Type*} [Fintype K]
    (ρ : Matrix A A ℂ) (σ : Matrix B B ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (M : K → Matrix A A ℂ) (N : K → Matrix B B ℂ)
    (hM : (∑ i, M i * M i) = (Fintype.card A : ℂ) • 1)
    (hN : (∑ i, N i * N i) = (Fintype.card B : ℂ) • 1)
    (hpρ : (∑ i, ((ρ * M i).trace ^ 2).re) ≤ 1)
    (hpσ : (∑ i, ((σ * N i).trace ^ 2).re) ≤ 1) :
    ((Fintype.card A : ℝ) - 1) + ((Fintype.card B : ℝ) - 1) ≤
      ∑ i, (variance (ρ ⊗ₖ σ) (M i ⊗ₖ (1 : Matrix B B ℂ) +
        (1 : Matrix A A ℂ) ⊗ₖ N i)).re := by
  simp only [variance_product_additive ρ σ hρ hσ, Complex.add_re, Finset.sum_add_distrib]
  exact add_le_add (local_variance_sum_ge_dim_sub_one ρ hρ M hM hpρ)
    (local_variance_sum_ge_dim_sub_one σ hσ N hN hpσ)

/-- The finite two-site separable form of the sum-of-variances test.
The local observables supply the actual completeness and expectation bounds. -/
theorem two_site_separable_variance_ge [DecidableEq A] [DecidableEq B]
    {K S : Type*} [Fintype K] [Fintype S]
    (w : S → ℝ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ)
    (hw : ∀ s, 0 ≤ w s) (hweights : ∑ s, w s = 1)
    (hX : ∀ s, (X s).PosSemidef) (hY : ∀ s, (Y s).PosSemidef)
    (htX : ∀ s, (X s).trace = 1) (htY : ∀ s, (Y s).trace = 1)
    (M : K → Matrix A A ℂ) (N : K → Matrix B B ℂ)
    (hM : (∑ i, M i * M i) = (Fintype.card A : ℂ) • 1)
    (hN : (∑ i, N i * N i) = (Fintype.card B : ℂ) • 1)
    (hMh : ∀ i, (M i).IsHermitian) (hNh : ∀ i, (N i).IsHermitian)
    (hpX : ∀ s, (∑ i, ((X s * M i).trace ^ 2).re) ≤ 1)
    (hpY : ∀ s, (∑ i, ((Y s * N i).trace ^ 2).re) ≤ 1) :
    ((Fintype.card A : ℝ) - 1) + ((Fintype.card B : ℝ) - 1) ≤
      ∑ i, (variance (∑ s, (w s : ℂ) • (X s ⊗ₖ Y s))
        (M i ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ N i)).re := by
  let L := ((Fintype.card A : ℝ) - 1) + ((Fintype.card B : ℝ) - 1)
  let O (i : K) := M i ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ N i
  have hO (i : K) : (O i).IsHermitian := by
    change (O i)ᴴ = O i
    simp only [O, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, (hMh i).eq, (hNh i).eq]
  have hxy (s : S) : (X s ⊗ₖ Y s).IsHermitian := ((hX s).kronecker (hY s)).isHermitian
  calc
    L = ∑ s, w s * L := by rw [← Finset.sum_mul, hweights, one_mul]
    _ ≤ ∑ s, w s * ∑ i, (variance (X s ⊗ₖ Y s) (O i)).re := by
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (two_site_variance_ge (X s) (Y s) (htX s) (htY s) M N hM hN (hpX s) (hpY s)) (hw s)
    _ = ∑ i, ∑ s, w s * (variance (X s ⊗ₖ Y s) (O i)).re := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      variance_mixture_re_ge w (fun s => X s ⊗ₖ Y s) (O i) hw hweights hxy (hO i)

end QatlibQuantumEntanglement.Papers.LightLevels26
