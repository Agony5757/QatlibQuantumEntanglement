module

public import QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
public import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.BlochProducts

/-!
# Trace-norm bounds for extended Bloch tensors

The affine extension in [LiEtAl2025, Eq. (5)] respects normalized
mixtures. Appendix C.1 then bounds the trace norm of a separable
mixture by the two local coefficient bounds, even with different
local dimensions and parameter lengths.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumEntanglement.Papers.TwoQubitPpt09

open QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm

open scoped Kronecker

variable {ι κ p q r s X Y I : Type*}
  [Fintype ι] [Fintype κ] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
  [Fintype X] [Fintype Y] [Fintype I]

/-- The extended tensor of a normalized bipartite input, with the two
local trace normalizations prescribed by Eq. (4). -/
noncomputable def extendedOf [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    Matrix (p ⊕ (q × X)) (r ⊕ (s × Y)) ℂ :=
  extended u v α β
    (fun i => a * (ρ * (O i ⊗ₖ (1 : Matrix κ κ ℂ))).trace)
    (fun j => b * (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ P j)).trace)
    (Matrix.of fun i j => (a * b) * (ρ * (O i ⊗ₖ P j)).trace)

private theorem trace_pair_mixture
    (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) (w : I → ℝ) (O : Matrix (ι × κ) (ι × κ) ℂ) :
    ((∑ i, (w i : ℂ) • ρ i) * O).trace = ∑ i, (w i : ℂ) * (ρ i * O).trace := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

omit [Fintype p] [Fintype q] [Fintype r] [Fintype s] [Fintype X] [Fintype Y] in
/-- Extended correlation respects mixtures with weights summing to one,
including the constant upper-left block of Eq. (5). -/
theorem extendedOf_mix [DecidableEq ι] [DecidableEq κ]
    (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) (w : I → ℝ) (hw : ∑ i, w i = 1)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    extendedOf (∑ i, (w i : ℂ) • ρ i) O P a b u v α β =
      ∑ i, (w i : ℂ) • extendedOf (ρ i) O P a b u v α β := by
  have hwC : (∑ i, (w i : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hw, Complex.ofReal_one]
  ext1 j k
  cases j <;> cases k <;>
    simp only [extendedOf, extended, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, trace_pair_mixture]
  · rw [← Finset.sum_mul, hwC, one_mul]
  all_goals
    simp only [Finset.mul_sum, Finset.sum_mul]
    congr 1
    funext i
    ring

/-- Squared Euclidean length of the augmented local coefficient vector
in Appendix C.1. -/
theorem augmented_sum_normSq (u : p → ℂ) (α : q → ℂ) (x : X → ℂ) :
    (∑ i, Complex.normSq (augmented u α x i)) =
      (∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) *
        (∑ i, Complex.normSq (x i)) := by
  simp only [Fintype.sum_sum_type, augmented, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The weighted trace-norm bound of Appendix C.1 for a separable mixture.
The local upper bounds enter as bounds on the squared lengths of each
local Bloch coefficient vector. -/
theorem extendedOf_separable_traceNorm_le
    [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [DecidableEq q] [DecidableEq X]
    [DecidableEq r] [DecidableEq s] [DecidableEq Y]
    (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hA : ∀ i, (A i).trace = 1) (hB : ∀ i, (B i).trace = 1)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ)
    (L R : ℝ)
    (hL : ∀ i, ∑ j, Complex.normSq (a * (A i * O j).trace) ≤ L)
    (hR : ∀ i, ∑ j, Complex.normSq (b * (B i * P j).trace) ≤ R) :
    (extendedOf (∑ i, (w i : ℂ) • (A i ⊗ₖ B i)) O P a b u v α β).traceNorm ≤
      Real.sqrt ((∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) * L) *
        Real.sqrt ((∑ i, Complex.normSq (v i)) + (∑ i, Complex.normSq (β i)) * R) := by
  let L' := Real.sqrt ((∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) * L)
  let R' := Real.sqrt ((∑ i, Complex.normSq (v i)) + (∑ i, Complex.normSq (β i)) * R)
  change _ ≤ L' * R'
  rw [extendedOf_mix _ w hw]
  have hproduct (i : I) :
      (extendedOf (A i ⊗ₖ B i) O P a b u v α β).traceNorm ≤ L' * R' := by
    rw [extendedOf, extended_product (A i) (B i) (hA i) (hB i), traceNorm_vecMulVec,
      augmented_sum_normSq, augmented_sum_normSq]
    exact mul_le_mul
      (Real.sqrt_le_sqrt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hL i)
        (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (α k)))))
      (Real.sqrt_le_sqrt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hR i)
        (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (β k)))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (rectangular_traceNorm_sum_le _ Finset.univ).trans ?_
  calc
    _ ≤ ∑ i, w i * (L' * R') := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hproduct i) (hw0 i)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

end QatlibQuantumEntanglement.Papers.TwoQubitPpt09
