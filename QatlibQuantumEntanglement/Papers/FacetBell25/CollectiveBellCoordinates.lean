module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collective Bell coordinates for deterministic strategies

The collective setting coordinates and their correction bounds in
arXiv:2511.07523v2, discussion around Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FacetBell25

variable {I : Type*} [Fintype I]

/-- Deterministic local spin sign. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The sum over sites of one setting's local outcomes. -/
def collective (a : I → Bool) : ℝ := ∑ i, sign (a i)

/-- The correction subtracting same-site factors from a collective product. -/
def sameSite (a b : I → Bool) : ℝ := ∑ i, sign (a i) * sign (b i)

private theorem site_decomposition (x y : Bool) :
    |sign x + sign y| = 1 + sign x * sign y ∧
      |sign x - sign y| = 1 - sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

/-- The collective coordinates satisfy the two extreme same-site
correction bounds in the source optimization. -/
theorem sameSite_bounds (a b : I → Bool) :
    -(Fintype.card I : ℝ) + |collective a + collective b| ≤ sameSite a b ∧
      sameSite a b ≤ (Fintype.card I : ℝ) - |collective a - collective b| := by
  have hplus : |collective a + collective b| ≤ (Fintype.card I : ℝ) + sameSite a b := by
    unfold collective sameSite
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i, |sign (a i) + sign (b i)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        simp only [(site_decomposition _ _).1, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
  have hminus : |collective a - collective b| ≤ (Fintype.card I : ℝ) - sameSite a b := by
    unfold collective sameSite
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |sign (a i) - sign (b i)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        simp only [(site_decomposition _ _).2, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- The two-site collective correlation equals the product of the
one-setting sums after removing the same-site correction. -/
theorem offDiagonal_eq_collective [DecidableEq I] (a b : I → Bool) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, sign (a i) * sign (b j)) =
      collective a * collective b - sameSite a b := by
  unfold collective sameSite
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := Finset.sum_erase_add (s := Finset.univ) (f := fun j => sign (a i) * sign (b j)) (Finset.mem_univ i)
  linarith

end QatlibQuantumEntanglement.Papers.FacetBell25
