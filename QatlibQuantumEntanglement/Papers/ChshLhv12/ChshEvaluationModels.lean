module

public import QatlibQuantumEntanglement.Papers.PptBell99.PptChsh
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite CHSH operator and sign evaluations

The grouped operator and the two numerical evaluations in arXiv:1204.3437v2,
§3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChshLhv12

open scoped Kronecker

/-- The ordinary dichotomic sign. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The same CHSH matrix has the grouped and expanded forms. -/
theorem operator_expand {A B : Type*} (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ) :
    QatlibQuantumEntanglement.Papers.PptBell99.chsh X X' Y Y' =
      X ⊗ₖ Y + X ⊗ₖ Y' + X' ⊗ₖ Y - X' ⊗ₖ Y' := by
  have hd : X' ⊗ₖ (Y - Y') = X' ⊗ₖ Y - X' ⊗ₖ Y' := by
    ext i j
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [QatlibQuantumEntanglement.Papers.PptBell99.chsh, Matrix.kronecker_add, hd]
  abel

/-- The four-term sign expression for a common deterministic label. -/
def pointScore (a a' b b' : Bool) : ℝ :=
  sign a * (sign b + sign b') + sign a' * (sign b - sign b')

/-- A deterministic assignment shared by the four terms has exact
absolute score two, for every choice of signs. -/
theorem pointScore_abs (a a' b b' : Bool) : |pointScore a a' b b'| = 2 := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> norm_num [pointScore, sign]

/-- A common distribution over deterministic labels preserves the
absolute bound two. -/
theorem mixture_abs_le {H : Type*} [Fintype H] (w : H → ℝ) (a a' b b' : H → Bool)
    (hw : ∀ k, 0 ≤ w k) (ht : ∑ k, w k = 1) :
    |∑ k, w k * pointScore (a k) (a' k) (b k) (b' k)| ≤ 2 := by
  calc
    _ ≤ ∑ k, |w k * pointScore (a k) (a' k) (b k) (b' k)| := Finset.abs_sum_le_sum_abs _ _
    _ = 2 := by simp only [abs_mul, abs_of_nonneg (hw _), pointScore_abs, ← Finset.sum_mul, ht, one_mul]

/-- Signed values of the two normalized grouped directions obey the
different 2√2 bound from the parallelogram identity. -/
theorem groupedDirection_abs_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b b' : E) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (s t : Bool) :
    |sign s * ‖b + b'‖ + sign t * ‖b - b'‖| ≤ 2 * Real.sqrt 2 := by
  have hsgn (r : Bool) : |sign r| = 1 := by cases r <;> norm_num [sign]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg b) (show (0 : ℝ) ≤ 1 by norm_num)).mpr hb
  have hb2' : ‖b'‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg b') (show (0 : ℝ) ≤ 1 by norm_num)).mpr hb'
  have hp := parallelogram_law_with_norm ℝ b b'
  have hs : (‖b + b'‖ + ‖b - b'‖) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    nlinarith [sq_nonneg (‖b + b'‖ - ‖b - b'‖), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ |sign s * ‖b + b'‖| + |sign t * ‖b - b'‖| := abs_add_le _ _
    _ = ‖b + b'‖ + ‖b - b'‖ := by
      simp only [abs_mul, hsgn, abs_of_nonneg (norm_nonneg _), one_mul]
    _ ≤ _ := (sq_le_sq₀ (by positivity) (by positivity)).mp hs

end QatlibQuantumEntanglement.Papers.ChshLhv12
