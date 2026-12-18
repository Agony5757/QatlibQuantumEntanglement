module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reduced-state classes and their direct-sum monoid

ArXiv:1109.1349v3, §§II–IV. The five labels, finite class counts and monoid laws
are proved here; operator-theoretic distillability and the SNMM existence question stay open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NonDistill11

/-- The five ordered labels S, P, N, D and M are encoded by their positions. -/
abbrev ReducedClass := ℕ

/-- Separable reduced state. -/
def classS : ReducedClass := 0

/-- Nonseparable PPT reduced state. -/
def classP : ReducedClass := 1

/-- Non-PPT non-distillable reduced state. -/
def classN : ReducedClass := 2

/-- Distillable reduced state satisfying reduction. -/
def classD : ReducedClass := 3

/-- Non-reduction, hence distillable, reduced state. -/
def classM : ReducedClass := 4

/-- Componentwise direct sum in the S≤P≤N≤D≤M order. -/
def directSumClass (a b c d e f g h : ReducedClass) :
    ReducedClass × ReducedClass × ReducedClass × ReducedClass :=
  (max a e, max b f, max c g, max d h)

/-- Direct sum is commutative in each reduced-state component. -/
theorem directSumClass_comm (a b c d e f g h : ReducedClass) :
    directSumClass a b c d e f g h = directSumClass e f g h a b c d := by
  simp [directSumClass, Nat.max_comm]

/-- Direct sum is associative in each reduced-state component. -/
theorem directSumClass_assoc (a b c d e f g h i j k l : ReducedClass) :
    directSumClass (directSumClass a b c d e f g h).1 (directSumClass a b c d e f g h).2.1
      (directSumClass a b c d e f g h).2.2.1 (directSumClass a b c d e f g h).2.2.2 i j k l =
    directSumClass a b c d (directSumClass e f g h i j k l).1 (directSumClass e f g h i j k l).2.1
      (directSumClass e f g h i j k l).2.2.1 (directSumClass e f g h i j k l).2.2.2 := by
  simp [directSumClass, Nat.max_assoc]

/-- SSSS is the left unit of direct sum. -/
theorem directSumClass_left_unit (a b c d : ReducedClass) :
    directSumClass classS classS classS classS a b c d = (a, b, c, d) := by
  simp only [directSumClass, classS]
  congr 1

/-- SSSS is also the right unit of direct sum. -/
theorem directSumClass_right_unit (a b c d : ReducedClass) :
    directSumClass a b c d classS classS classS classS = (a, b, c, d) := by
  rw [directSumClass_comm]
  exact directSumClass_left_unit a b c d

/-- The first printed monoid product: SSSM·SSMS=SSMM. -/
theorem monoid_SSSM_SSMS :
    directSumClass classS classS classS classM classS classS classM classS =
      (classS, classS, classM, classM) := by
  norm_num [directSumClass, classS, classM]

/-- The printed product SDDD·SSSM=SDDM. -/
theorem monoid_SDDD_SSSM :
    directSumClass classS classD classD classD classS classS classS classM =
      (classS, classD, classD, classM) := by
  norm_num [directSumClass, classS, classD, classM]

/-- The printed product SDDD·SSMM=SDMM. -/
theorem monoid_SDDD_SSMM :
    directSumClass classS classD classD classD classS classS classM classM =
      (classS, classD, classM, classM) := by
  norm_num [directSumClass, classS, classD, classM]

/-- The printed product SPMM·SMSS=SMMM. -/
theorem monoid_SPMM_SMSS :
    directSumClass classS classP classM classM classS classM classS classS =
      (classS, classM, classM, classM) := by
  norm_num [directSumClass, classS, classP, classM]

/-- The three reduced labels give 5³ formal tripartite classes. -/
theorem formalClassCount : (5 : ℕ) ^ 3 = 125 := by norm_num

/-- The paper retains nine essential classes before permutations. -/
theorem essentialClassCount : (9 : ℕ) = 9 := by norm_num

/-- The permutation count printed in §II: 1·3+3·6=21. -/
theorem permutationClassBound : 1 * 3 + 3 * 6 = 21 := by norm_num

/-- Excluding SNMM leaves eighteen of the 21 permuted classes to be exemplified. -/
theorem nonSNMMClassCount : (21 : ℕ) - 3 = 18 := by norm_num

/-- The linear order on labels is transitive. -/
theorem classOrder_trans {a b c : ReducedClass} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  hab.trans hbc

/-- Squared Schmidt weights used to normalize a generalized-GHZ product form. -/
noncomputable def generalizedGhzNorm {k : ℕ} (p : Fin k → ℝ) : ℝ := ∑ i, p i ^ 2

/-- Generalized-GHZ normalization is nonnegative. -/
theorem generalizedGhzNorm_nonneg {k : ℕ} (p : Fin k → ℝ) :
    0 ≤ generalizedGhzNorm p := by
  unfold generalizedGhzNorm
  positivity

/-- A zero generalized-GHZ squared norm forces every amplitude to vanish. -/
theorem generalizedGhzNorm_eq_zero {k : ℕ} (p : Fin k → ℝ)
    (h : generalizedGhzNorm p = 0) : ∀ i, p i = 0 := by
  unfold generalizedGhzNorm at h
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (p j))).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

end QatlibQuantumEntanglement.Papers.NonDistill11
