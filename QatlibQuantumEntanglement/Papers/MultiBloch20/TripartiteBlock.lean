module

public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import QuantumInfo.ForMathlib.Matrix

/-!
# Bloch block for three separate factors

Zhao, Zhang, Jing and Wang, arXiv:2004.11525v1,
Theorems 2 and 5 and Eqs. (15)–(20), (38)–(39).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiBloch20

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open scoped Kronecker

variable {A B C D I J K S : Type*}
variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]

/-- The block of Eq. (15), with rows indexed by the augmented first
factor and columns by the augmented second factor and the third factor. -/
def tripartiteBlock (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (R : K → Matrix C C ℂ)
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    Matrix (Unit ⊕ I) ((Unit ⊕ J) × K) ℂ :=
  correlation (augmentedObservables (fun _ : Unit => 1) P)
    (fun q => augmentedObservables (fun _ : Unit => 1) Q q.1 ⊗ₖ R q.2) ρ

/-- The source's three-party block is an outer product on every product input. -/
theorem tripartiteBlock_product
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (R : K → Matrix C C ℂ)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (Z : Matrix C C ℂ)
    (hX : X.trace = 1) (hY : Y.trace = 1) :
    tripartiteBlock P Q R (X ⊗ₖ (Y ⊗ₖ Z)) =
      vecMulVec (Sum.elim (fun _ : Unit => 1) (fun i => (X * P i).trace))
        (fun q => Sum.elim (fun _ : Unit => 1) (fun j => (Y * Q j).trace) q.1 *
          (Z * R q.2).trace) := by
  rw [tripartiteBlock, correlation_kronecker, trace_augmentedObservables _ _ _ hX]
  congr 1
  funext q
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  exact congrArg (fun f => f q.1 * (Z * R q.2).trace) (trace_augmentedObservables _ _ _ hY)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype S]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The trace norm bound in Eq. (20), in terms of the upper bounds for
the local squared Bloch lengths and the local H length. -/
theorem tripartiteBlock_traceNorm_le
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (R : K → Matrix C C ℂ)
    (p : S → ℝ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ) (Z : S → Matrix C C ℂ)
    {a b c : ℝ}
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (hX : ∀ s, (X s).trace = 1) (hY : ∀ s, (Y s).trace = 1)
    (hP : ∀ s, coefficientNorm (fun i => (X s * P i).trace) ^ 2 ≤ a)
    (hQ : ∀ s, coefficientNorm (fun j => (Y s * Q j).trace) ^ 2 ≤ b)
    (hR : ∀ s, coefficientNorm (fun k => (Z s * R k).trace) ≤ c) :
    (tripartiteBlock P Q R (∑ s, (p s : ℂ) • (X s ⊗ₖ (Y s ⊗ₖ Z s)))).traceNorm ≤
      Real.sqrt (1 + a) * (Real.sqrt (1 + b) * c) := by
  let L (s : S) := Sum.elim (fun _ : Unit => (1 : ℂ)) (fun i => (X s * P i).trace)
  let M (s : S) := Sum.elim (fun _ : Unit => (1 : ℂ)) (fun j => (Y s * Q j).trace)
  let N (s : S) (k : K) := (Z s * R k).trace
  have hone : coefficientNorm (fun _ : Unit => (1 : ℂ)) ^ 2 = 1 := by
    simp [coefficientNorm_sq]
  have hmix :
      tripartiteBlock P Q R (∑ s, (p s : ℂ) • (X s ⊗ₖ (Y s ⊗ₖ Z s))) =
        ∑ s, (p s : ℂ) • vecMulVec (L s) (fun q => M s q.1 * N s q.2) := by
    rw [tripartiteBlock, correlation_weighted_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← tripartiteBlock, tripartiteBlock_product P Q R _ _ _ (hX s) (hY s)]
  rw [hmix]
  refine traceNorm_weighted_rankOne_le p _ _ _ _ hp ht (Real.sqrt_nonneg _) ?_ ?_
  · intro s
    change coefficientNorm (Sum.elim (fun _ : Unit => (1 : ℂ)) _) ≤ _
    rw [coefficientNorm_sumElim, hone]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (hP s))
  · intro s
    rw [coefficientNorm_tensor]
    have hs : coefficientNorm (M s) ≤ Real.sqrt (1 + b) := by
      change coefficientNorm (Sum.elim (fun _ : Unit => (1 : ℂ)) _) ≤ _
      rw [coefficientNorm_sumElim, hone]
      exact Real.sqrt_le_sqrt (add_le_add le_rfl (hQ s))
    exact mul_le_mul hs (hR s) (coefficientNorm_nonneg _) (Real.sqrt_nonneg _)

/-- Theorem 2, with the local dimension scaling of Eq. (16). -/
theorem fullySeparable_traceNorm_le
    (P : I → Matrix A A ℂ) (Q : J → Matrix B B ℂ) (R : K → Matrix C C ℂ)
    (p : S → ℝ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ) (Z : S → Matrix C C ℂ)
    {df dg dh : ℝ} (hf : 0 < df) (hg : 0 < dg)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (hX : ∀ s, (X s).trace = 1) (hY : ∀ s, (Y s).trace = 1)
    (hP : ∀ s, coefficientNorm (fun i => (X s * P i).trace) ^ 2 ≤ 2 * (df - 1) / df)
    (hQ : ∀ s, coefficientNorm (fun j => (Y s * Q j).trace) ^ 2 ≤ 2 * (dg - 1) / dg)
    (hR : ∀ s, coefficientNorm (fun k => (Z s * R k).trace) ≤ 2 * (dh - 1) / dh) :
    (tripartiteBlock P Q R (∑ s, (p s : ℂ) • (X s ⊗ₖ (Y s ⊗ₖ Z s)))).traceNorm ≤
      (2 * (dh - 1) / dh) * Real.sqrt (((3 * df - 2) * (3 * dg - 2)) / (df * dg)) := by
  have h := tripartiteBlock_traceNorm_le P Q R p X Y Z hp ht hX hY hP hQ hR
  have hd₁ : 1 + 2 * (df - 1) / df = (3 * df - 2) / df := by field_simp; ring
  have hd₂ : 1 + 2 * (dg - 1) / dg = (3 * dg - 2) / dg := by field_simp; ring
  have hb := h
  rw [hd₁, hd₂, ← mul_assoc] at hb
  have hrew : ((3 * df - 2) * (3 * dg - 2)) / (df * dg) =
      ((3 * df - 2) / df) * ((3 * dg - 2) / dg) := by rw [div_mul_div_comm]
  rw [hrew, Real.sqrt_mul']
  · simpa only [mul_comm (2 * (dh - 1) / dh)] using hb
  · -- An empty decomposition cannot have total weight one.
    obtain ⟨s⟩ : Nonempty S := by
      by_contra hS
      let _ := not_nonempty_iff.mp hS
      simp at ht
    rw [← hd₂]
    linarith [sq_nonneg (coefficientNorm (fun j => (Y s * Q j).trace)), hQ s]

omit [Fintype K] [DecidableEq K] in
/-- Equation (38) retains the third party's marginal coefficients when
the third factor also contains a fourth party. -/
theorem grouped_lastCoefficients [Fintype D] [DecidableEq D]
    (Z : Matrix (C × D) (C × D) ℂ) (R : K → Matrix C C ℂ) :
    (fun k => (Z * (R k ⊗ₖ (1 : Matrix D D ℂ))).trace) =
      fun k => (Z.traceRight * R k).trace := by
  funext k
  exact Matrix.trace_mul_kron_one_right Z (R k)

end QatlibQuantumEntanglement.Papers.MultiBloch20
