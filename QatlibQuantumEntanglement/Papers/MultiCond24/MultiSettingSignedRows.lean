module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic sign rows of the multi-settings Bell expression

Bhowmick et al., arXiv:2408.10350v1, Eqs. (1)–(2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiCond24

/-- Each measurement outcome contributes a sign. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

private theorem sign_mul (a b : Bool) : sign a * sign b = sign (xor a b) := by
  cases a <;> cases b <;> norm_num [sign]

/-- The sign-table rows keep the coefficient of the first Bob
setting positive and enumerate all the other coefficient signs. -/
def row {I : Type*} [Fintype I] (b₀ : Bool) (b x : I → Bool) : ℝ :=
  sign b₀ + ∑ i, sign (x i) * sign (b i)

/-- The scalar Bell value for a pair of deterministic tables. -/
def value {I : Type*} [Fintype I] [DecidableEq I] (a : (I → Bool) → Bool) (b₀ : Bool) (b : I → Bool) : ℝ :=
  ∑ x, sign (a x) * row b₀ b x

private theorem row_abs_permuted {I : Type*} [Fintype I] (b₀ : Bool) (b x : I → Bool) :
    |row b₀ b x| = |1 + ∑ i, sign (x i ^^ b i ^^ b₀)| := by
  have h (t : Bool) : sign t * sign t = 1 := by cases t <;> norm_num [sign]
  have habs : |sign b₀|=1 := by cases b₀ <;> norm_num [sign]
  have he (i : I) : sign (x i) * sign (b i) =
      sign b₀ * sign (x i ^^ b i ^^ b₀) := by
    rw [← sign_mul, ← sign_mul]
    calc
      _ = (sign b₀*sign b₀) * (sign (x i)*sign (b i)) := by rw [h,one_mul]
      _ = _ := by ring
  unfold row
  simp only [he, ← Finset.mul_sum]
  rw [show sign b₀+sign b₀ * (∑ i, sign (x i ^^ b i ^^ b₀)) =
    sign b₀ * (1+∑ i, sign (x i ^^ b i ^^ b₀)) by ring, abs_mul, habs, one_mul]

/-- Changing Bob's deterministic answers merely permutes the
absolute row values, including the choice at the distinguished setting. -/
theorem sum_abs_rows (I : Type*) [Fintype I] [DecidableEq I] (b₀ : Bool) (b : I → Bool) :
    ∑ x, |row b₀ b x| = ∑ x : I → Bool, |1+∑ i, sign (x i)| := by
  classical
  let f (x : I → Bool) (i : I) : Bool := x i ^^ b i ^^ b₀
  have hh : Function.Involutive f := by
    intro x
    funext i
    change ((x i ^^ b i ^^ b₀) ^^ b i ^^ b₀) = x i
    cases x i <;> cases b i <;> cases b₀ <;> rfl
  let e := hh.toPerm
  exact Fintype.sum_equiv e _ _ (fun x => row_abs_permuted b₀ b x)

/-- The finite deterministic value is bounded by the same absolute row
sum for every Bob strategy. -/
theorem local_value_le {I : Type*} [Fintype I] [DecidableEq I] (a : (I → Bool) → Bool)
    (b₀ : Bool) (b : I → Bool) :
    value a b₀ b ≤ ∑ x : I → Bool, |1+∑ i, sign (x i)| := by
  rw [← sum_abs_rows I b₀ b]
  unfold value
  apply Finset.sum_le_sum
  intro x _
  cases h : a x
  · simp [sign,le_abs_self]
  · simp [sign,neg_le_abs]

/-- Choosing Alice's outcome sign to match each row achieves the exact
finite local bound for every Bob assignment. -/
theorem local_value_attained {I : Type*} [Fintype I] [DecidableEq I] (b₀ : Bool) (b : I → Bool) :
    ∃ a, value a b₀ b = ∑ x : I → Bool, |1+∑ i, sign (x i)| := by
  classical
  refine ⟨fun x => decide (row b₀ b x<0), ?_⟩
  rw [← sum_abs_rows I b₀ b]
  unfold value
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : row b₀ b x<0
  · simp [h, sign,abs_of_neg h]
  · simp [h, sign,abs_of_nonneg (le_of_not_gt h)]

end QatlibQuantumEntanglement.Papers.MultiCond24
