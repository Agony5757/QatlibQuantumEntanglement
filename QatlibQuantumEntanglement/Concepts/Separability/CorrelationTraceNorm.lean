module

public import QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Correlation matrices and trace norms of product mixtures
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
open scoped Kronecker

/-- The Euclidean length of a finite array of complex coefficients. -/
noncomputable def coefficientNorm {I : Type*} [Fintype I] (x : I → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (x i))

theorem coefficientNorm_nonneg {I : Type*} [Fintype I] (x : I → ℂ) : 0 ≤ coefficientNorm x :=
  Real.sqrt_nonneg _

theorem coefficientNorm_sq {I : Type*} [Fintype I] (x : I → ℂ) :
    coefficientNorm x ^ 2 = ∑ i, Complex.normSq (x i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i))

theorem coefficientNorm_sumElim {I J : Type*} [Fintype I] [Fintype J] (x : I → ℂ) (y : J → ℂ) :
    coefficientNorm (Sum.elim x y) = Real.sqrt (coefficientNorm x ^ 2 + coefficientNorm y ^ 2) := by
  rw [coefficientNorm_sq, coefficientNorm_sq, coefficientNorm, Fintype.sum_sum_type]
  rfl

theorem coefficientNorm_tensor {I J : Type*} [Fintype I] [Fintype J] (x : I → ℂ) (y : J → ℂ) :
    coefficientNorm (fun p : I × J => x p.1 * y p.2) = coefficientNorm x * coefficientNorm y := by
  unfold coefficientNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i))]
  simp only [Fintype.sum_prod_type, Complex.normSq_mul, ← Finset.mul_sum, Finset.sum_mul]

/-- The two-body correlation matrix obtained by tracing the joint state
against products from the two given observable families. -/
def correlation {A B I J : Type*} [Fintype A] [Fintype B]
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix I J ℂ :=
  Matrix.of fun i j => (ρ * (P i ⊗ₖ Q j)).trace

/-- Stack scalar multiples of the identity above an observable family. -/
def augmentedObservables {A I J : Type*} [DecidableEq A]
    (a : I → ℂ) (P : J → Matrix A A ℂ) : I ⊕ J → Matrix A A ℂ :=
  Sum.elim (fun i => a i • 1) P

theorem trace_augmentedObservables {A I J : Type*} [Fintype A] [DecidableEq A]
    (a : I → ℂ) (P : J → Matrix A A ℂ) (ρ : Matrix A A ℂ) (hρ : ρ.trace = 1) :
    (fun k => (ρ * augmentedObservables a P k).trace) =
      Sum.elim a (fun j => (ρ * P j).trace) := by
  funext k
  cases k <;> simp [augmentedObservables, Matrix.trace_smul, hρ]

/-- Correlation coefficients in a product factorize exactly. -/
theorem correlation_kronecker {A B I J : Type*} [Fintype A] [Fintype B]
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    correlation P Q (X ⊗ₖ Y) = vecMulVec (fun i => (X * P i).trace) (fun j => (Y * Q j).trace) := by
  ext1 i j
  simp only [correlation, Matrix.of_apply, Matrix.vecMulVec_apply, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

/-- The correlation matrix commutes with finite mixtures. -/
theorem correlation_weighted_sum {A B I J S : Type*} [Fintype A] [Fintype B] [Fintype S]
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ)
    (p : S → ℝ) (ρ : S → Matrix (A × B) (A × B) ℂ) :
    correlation P Q (∑ s, (p s : ℂ) • ρ s) = ∑ s, (p s : ℂ) • correlation P Q (ρ s) := by
  ext1 i j
  simp only [correlation, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]

/-- A finite convex mixture of product coefficient arrays has trace norm
bounded by the product of uniform bounds on the two local lengths. -/
theorem traceNorm_weighted_rankOne_le {I J S : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype S]
    (p : S → ℝ) (x : S → I → ℂ) (y : S → J → ℂ) (a b : ℝ)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (ha : 0 ≤ a)
    (hx : ∀ s, coefficientNorm (x s) ≤ a) (hy : ∀ s, coefficientNorm (y s) ≤ b) :
    (∑ s, (p s : ℂ) • vecMulVec (x s) (y s)).traceNorm ≤ a * b := by
  calc
    _ ≤ ∑ s, ((p s : ℂ) • vecMulVec (x s) (y s)).traceNorm :=
      rectangular_traceNorm_sum_le _ Finset.univ
    _ ≤ ∑ s, p s * (a * b) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Matrix.traceNorm_smul, traceNorm_vecMulVec, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp s)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hx s) (hy s) (coefficientNorm_nonneg _) ha) (hp s)
    _ = a * b := by rw [← Finset.sum_mul, ht, one_mul]

end QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
