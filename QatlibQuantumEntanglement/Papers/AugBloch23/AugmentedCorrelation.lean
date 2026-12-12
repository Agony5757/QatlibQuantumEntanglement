module

public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import QuantumInfo.ForMathlib.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite separability from augmented Bloch matrices

arXiv:2305.00460v2, Eqs. (2), (6)–(8) and Theorems 1–2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AugBloch23

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped Kronecker ComplexOrder MatrixOrder

variable {A B I J U V S : Type*}
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The augmented matrix in Eq. (6). The local observable families
include the dimension-dependent Bloch coefficient scaling. -/
def augmentedBloch (α : U → ℂ) (β : V → ℂ)
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (U ⊕ I) (V ⊕ J) ℂ :=
  correlation (augmentedObservables α P) (augmentedObservables β Q) ρ

/-- The four blocks of Eq. (6) form a single outer product for product states. -/
theorem augmentedBloch_product (α : U → ℂ) (β : V → ℂ)
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (hX : X.trace = 1) (hY : Y.trace = 1) :
    augmentedBloch α β P Q (X ⊗ₖ Y) =
      vecMulVec (Sum.elim α (fun i => (X * P i).trace)) (Sum.elim β (fun j => (Y * Q j).trace)) := by
  rw [augmentedBloch, correlation_kronecker, trace_augmentedObservables _ _ _ hX,
    trace_augmentedObservables _ _ _ hY]

private theorem trace_square_re_le_one {ρ : Matrix A A ℂ}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : (ρ * ρ).trace.re ≤ 1 := by
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    simpa [htrace, Complex.re_sum] using h.symm
  have hbound i : hρ.isHermitian.eigenvalues i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hle : ρ ≤ (1 : Matrix A A ℂ) := by
    simpa using (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hρ.isHermitian 1).mp hbound
  have h := trace_mul_posSemidef_nonneg hρ (Matrix.le_iff.mp hle)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htrace, Complex.nonneg_iff] at h
  simpa only [Complex.sub_re, Complex.one_re, sub_nonneg] using h.1

variable [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype S]

omit [Fintype B] [DecidableEq B] in
/-- The local squared Bloch radius for the source's normalization,
obtained from the exact trace-square identity and positivity. -/
theorem blochCoefficients_sq_le [Nonempty A]
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (P : I → Matrix A A ℂ) (r : I → ℝ)
    (hexpand : ρ = (Fintype.card A : ℂ)⁻¹ • (1 + ∑ i, (r i : ℂ) • P i))
    (hcoord : ∀ i, (ρ * P i).trace = 2 * (r i : ℂ) / (Fintype.card A : ℂ)) :
    ∑ i, r i ^ 2 ≤ (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) / 2 := by
  let d : ℝ := Fintype.card A
  have hd : 0 < d := by
    change (0 : ℝ) < (Fintype.card A : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hsum : (∑ i, r i * (2 * r i / d)) = (2 / d) * ∑ i, r i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htr : (ρ * ρ).trace = ((d⁻¹ * (1 + (2 / d) * ∑ i, r i ^ 2) : ℝ) : ℂ) := by
    calc
      _ = (ρ * ((Fintype.card A : ℂ)⁻¹ • (1 + ∑ i, (r i : ℂ) • P i))).trace :=
        congrArg (fun Z => (ρ * Z).trace) hexpand
      _ = ((d⁻¹ * (1 + ∑ i, r i * (2 * r i / d)) : ℝ) : ℂ) := by
        simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum, trace_smul,
          trace_add, trace_sum, htrace, smul_eq_mul, hcoord]
        simp [d, Complex.ofReal_sum]
      _ = _ := by rw [hsum]
  have hpurity := trace_square_re_le_one hρ htrace
  rw [htr, Complex.ofReal_re] at hpurity
  have hm := mul_le_mul_of_nonneg_left hpurity hd.le
  rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul, mul_one] at hm
  have hn := mul_le_mul_of_nonneg_left hm hd.le
  rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hd.ne'] at hn
  change ∑ i, r i ^ 2 ≤ d * (d - 1) / 2
  nlinarith

/-- Theorem 1 for a finite separable decomposition. The local bounds
are the pure-state Bloch radii in Eq. (2). -/
theorem augmentedBloch_separable_bound [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (α : U → ℂ) (β : V → ℂ) (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ)
    (p : S → ℝ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (hX : ∀ s, (X s).trace = 1) (hY : ∀ s, (Y s).trace = 1)
    (hP : ∀ s, coefficientNorm (fun i => (X s * P i).trace) ^ 2 ≤
      (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) / 2)
    (hQ : ∀ s, coefficientNorm (fun j => (Y s * Q j).trace) ^ 2 ≤
      (Fintype.card B : ℝ) * ((Fintype.card B : ℝ) - 1) / 2) :
    (augmentedBloch α β P Q (∑ s, (p s : ℂ) • (X s ⊗ₖ Y s))).traceNorm ≤
      Real.sqrt (coefficientNorm α ^ 2 + (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) / 2) *
        Real.sqrt (coefficientNorm β ^ 2 + (Fintype.card B : ℝ) * ((Fintype.card B : ℝ) - 1) / 2) := by
  have hmix :
      augmentedBloch α β P Q (∑ s, (p s : ℂ) • (X s ⊗ₖ Y s)) =
        ∑ s, (p s : ℂ) • vecMulVec (Sum.elim α (fun i => (X s * P i).trace))
          (Sum.elim β (fun j => (Y s * Q j).trace)) := by
    rw [augmentedBloch, correlation_weighted_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← augmentedBloch, augmentedBloch_product α β P Q _ _ (hX s) (hY s)]
  rw [hmix]
  refine traceNorm_weighted_rankOne_le p _ _ _ _ hp ht (Real.sqrt_nonneg _) ?_ ?_
  · intro s
    rw [coefficientNorm_sumElim]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (hP s))
  · intro s
    rw [coefficientNorm_sumElim]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (hQ s))

/-- The scalar equality behind the balanced choice of parameters in Eq. (8). -/
theorem balanced_radius_bound {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbalance : a ^ 2 * y = b ^ 2 * x) :
    Real.sqrt (a ^ 2 + x) * Real.sqrt (b ^ 2 + y) = |a * b| + Real.sqrt (x * y) := by
  have hab : 0 ≤ |a * b| := abs_nonneg _
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hprod : |a * b| * Real.sqrt (x * y) = a ^ 2 * y := by
    have hL : 0 ≤ |a * b| * Real.sqrt (x * y) := mul_nonneg hab (Real.sqrt_nonneg _)
    have hR : 0 ≤ a ^ 2 * y := mul_nonneg (sq_nonneg _) hy
    apply (sq_eq_sq₀ hL hR).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt hxy]
    calc
      _ = (a ^ 2 * y) * (b ^ 2 * x) := by ring
      _ = _ := by
        rw [← hbalance]
        ring
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [hprod, sq_abs (a * b), Real.sq_sqrt hxy]

end QatlibQuantumEntanglement.Papers.AugBloch23
