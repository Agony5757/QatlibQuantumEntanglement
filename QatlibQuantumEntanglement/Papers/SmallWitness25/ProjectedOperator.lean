module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite projected-operator witness conditions

Grzelka, Skowronek and Życzkowski, arXiv:2506.09298v4, Eqs. (4)–(5)
and Proposition 3.1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SmallWitness25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- The linear insertion of the fixed second-system ket w. -/
def insertion (w : B → ℂ) : Matrix (A × B) A ℂ :=
  Matrix.of fun i a => if i.1 = a then w i.2 else 0

omit [Fintype B] in
private theorem insertion_mulVec (v : A → ℂ) (w : B → ℂ) :
    insertion w *ᵥ v = prodVec v w := by
  funext i
  simp [insertion, Matrix.mulVec, dotProduct, prodVec, mul_comm]

/-- The projected operator in Eq. (5). -/
def projected (X : Matrix (A × B) (A × B) ℂ) (w : B → ℂ) : Matrix A A ℂ :=
  (insertion w)ᴴ * X * insertion w

/-- Equation (5) calculates the contraction in computational coordinates. -/
theorem projected_apply (X : Matrix (A × B) (A × B) ℂ) (w : B → ℂ) (a c : A) :
    projected X w a c = ∑ j, ∑ k, star (w j) * X (a,j) (c,k) * w k := by
  have hright (i : A × B) :
      (X * (insertion w : Matrix (A × B) A ℂ) : Matrix (A × B) A ℂ) i c =
        ∑ k, X i (c,k) * w k := by
    simp [Matrix.mul_apply, insertion, Fintype.sum_prod_type, mul_ite]
  rw [projected, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hright, Matrix.conjTranspose_apply]
  simp [insertion, Fintype.sum_prod_type, apply_ite, Finset.mul_sum, mul_assoc]

/-- Equation (4) is the projected matrix's quadratic form. -/
theorem projected_quadratic (X : Matrix (A × B) (A × B) ℂ) (v : A → ℂ) (w : B → ℂ) :
    star v ⬝ᵥ (projected X w *ᵥ v) =
      star (prodVec v w) ⬝ᵥ (X *ᵥ prodVec v w) := by
  rw [projected, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, insertion_mulVec,
    dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, ← insertion_mulVec]

private theorem projected_isHermitian {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.IsHermitian) (w : B → ℂ) : (projected X w).IsHermitian := by
  change (projected X w)ᴴ = projected X w
  simp only [projected, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

/-- Block positivity on every product vector is equivalent to positivity
of every projected operator. -/
theorem block_positive_iff_projected {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.IsHermitian) :
    (∀ (v : A → ℂ) (w : B → ℂ), 0 ≤ star (prodVec v w) ⬝ᵥ (X *ᵥ prodVec v w)) ↔
      ∀ w, (projected X w).PosSemidef := by
  constructor
  · intro h w
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    exact ⟨projected_isHermitian hX w, fun v => by rw [projected_quadratic]; exact h v w⟩
  · intro h v w
    simpa only [projected_quadratic] using (h w).dotProduct_mulVec_nonneg v

/-- Trace and determinant characterize positivity of any Hermitian qubit
operator. The trace and determinant are real on this domain. -/
theorem qubit_posSemidef_iff_trace_det {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    X.PosSemidef ↔ 0 ≤ X.trace.re ∧ 0 ≤ X.det.re := by
  have ht : X.trace.re = hX.eigenvalues 0 + hX.eigenvalues 1 := by
    rw [hX.trace_eq_sum_eigenvalues, Fin.sum_univ_two, Complex.add_re]
    rfl
  have hd : X.det.re = hX.eigenvalues 0 * hX.eigenvalues 1 := by
    rw [hX.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    change (((hX.eigenvalues 0 : ℝ) : ℂ) * ((hX.eigenvalues 1 : ℝ) : ℂ)).re = _
    simp
  rw [hX.posSemidef_iff_eigenvalues_nonneg, ht, hd]
  constructor
  · intro h
    exact ⟨add_nonneg (h 0) (h 1), mul_nonneg (h 0) (h 1)⟩
  · rintro ⟨hsum, hprod⟩ i
    have h0 : 0 ≤ hX.eigenvalues 0 := by
      by_contra! hn
      have h1 : 0 < hX.eigenvalues 1 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hn h1)
    have h1 : 0 ≤ hX.eigenvalues 1 := by
      by_contra! hn
      have h0' : 0 < hX.eigenvalues 0 := by linarith
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg h0' hn)
    fin_cases i
    · exact h0
    · exact h1

/-- The trace over the first tensor factor used to decide the projected
trace test, evaluated in the same product basis. -/
def firstPartialTrace (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun j k => ∑ i, X (i,j) (i,k)

omit [Fintype B] [DecidableEq A] in
private theorem firstPartialTrace_isHermitian {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.IsHermitian) : (firstPartialTrace X).IsHermitian := by
  ext j k
  simp only [firstPartialTrace, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun hX.eq (i,j)) (i,k)

/-- The projected trace is the partial trace's quadratic form, giving
the finite contraction in Eqs. (6)–(7). -/
theorem projected_trace_eq_partialTrace_quadratic
    (X : Matrix (A × B) (A × B) ℂ) (w : B → ℂ) :
    (projected X w).trace = star w ⬝ᵥ (firstPartialTrace X *ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag_apply, projected_apply, dotProduct, Matrix.mulVec,
    firstPartialTrace, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
  calc
    (∑ i : A, ∑ j : B, ∑ k : B, star (w j) * X (i,j) (i,k) * w k) =
        ∑ j : B, ∑ i : A, ∑ k : B, star (w j) * X (i,j) (i,k) * w k := Finset.sum_comm
    _ = ∑ j : B, ∑ k : B, ∑ i : A, star (w j) * X (i,j) (i,k) * w k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [mul_assoc]

/-- Proposition 3.2. The projected trace test reduces to the actual
trace of the full matrix and the two-by-two partial trace determinant. -/
theorem projected_trace_nonnegative_iff
    {X : Matrix (A × Fin 2) (A × Fin 2) ℂ} (hX : X.IsHermitian) :
    (∀ w, 0 ≤ (projected X w).trace) ↔
      0 ≤ X.trace.re ∧
      ‖firstPartialTrace X 0 1‖ ^ 2 ≤ (firstPartialTrace X 0 0).re * (firstPartialTrace X 1 1).re := by
  let H := firstPartialTrace X
  have hH : H.IsHermitian := firstPartialTrace_isHermitian hX
  have htrace : H.trace = X.trace := by
    simp only [H, firstPartialTrace, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hre (i : Fin 2) : (H i i).im = 0 := by
    have hi := congrArg Complex.im (congrFun (congrFun hH.eq i) i)
    simp [Matrix.conjTranspose_apply, RCLike.star_def] at hi
    linarith
  have hentry : H 1 0 = star (H 0 1) :=
    (congrFun (congrFun hH.eq 1) 0).symm
  have hdet : H.det.re = (H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2 := by
    rw [Matrix.det_fin_two, hentry, RCLike.star_def, Complex.mul_conj',
      Complex.sub_re, Complex.mul_re, hre 0, hre 1, zero_mul, sub_zero,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  change (∀ w, 0 ≤ (projected X w).trace) ↔
    0 ≤ X.trace.re ∧ ‖H 0 1‖ ^ 2 ≤ (H 0 0).re * (H 1 1).re
  have hcrit : ‖H 0 1‖ ^ 2 ≤ (H 0 0).re * (H 1 1).re ↔ 0 ≤ H.det.re := by
    rw [hdet, sub_nonneg]
  rw [← htrace, hcrit, ← qubit_posSemidef_iff_trace_det hH,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [projected_trace_eq_partialTrace_quadratic, show firstPartialTrace X = H from rfl,
    hH, true_and]

/-- A two-qubit Hermitian matrix is block positive exactly when all of
its projected trace and determinant tests in Proposition 3.1 hold. -/
theorem qubit_block_positive_iff_trace_det
    {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hX : X.IsHermitian) :
    (∀ (v w : Fin 2 → ℂ), 0 ≤ star (prodVec v w) ⬝ᵥ (X *ᵥ prodVec v w)) ↔
      ∀ w, 0 ≤ (projected X w).trace.re ∧ 0 ≤ (projected X w).det.re := by
  rw [block_positive_iff_projected hX]
  exact forall_congr' fun w => qubit_posSemidef_iff_trace_det (projected_isHermitian hX w)

end QatlibQuantumEntanglement.Papers.SmallWitness25
