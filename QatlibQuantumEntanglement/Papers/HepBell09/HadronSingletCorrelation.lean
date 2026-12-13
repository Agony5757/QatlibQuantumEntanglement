module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The spin singlet and the three-direction Bell expression

Hao et al., arXiv:0904.1000v1, Eqs. (3)–(5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HepBell09

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open QatlibQuantumEntanglement.Papers.FullBloch25
open scoped Kronecker

/-- The actual singlet trace of two spin projections. -/
noncomputable def correlation (a b : Fin 3 → ℝ) : ℝ :=
  (singletProjector * (observable a ⊗ₖ observable b)).trace.re

/-- The singlet correlation is the negative Cartesian inner product on
all three spatial axes. -/
theorem correlation_eq (a b : Fin 3 → ℝ) :
    correlation a b = -(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by
  norm_num [correlation, singletProjector, singletAmplitude, observable, Matrix.trace,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
    pureState, Matrix.vecMulVec_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, smul_eq_mul]
  ring

/-- The classical correlation with perfect same-setting anticorrelation. -/
def localCorrelation {H : Type*} [Fintype H] {X : Type*}
    (q : H → ℝ) (s : X → H → Bool) (a b : X) : ℝ :=
  ∑ h, q h * (if s a h = s b h then -1 else 1)

/-- Common nonnegative normalized local weights together with perfect
same-setting anticorrelation imply Bell's three-direction inequality. -/
theorem local_bell_bound {H : Type*} [Fintype H] {X : Type*}
    (q : H → ℝ) (s : X → H → Bool) (hq : ∀ h, 0 ≤ q h)
    (hn : ∑ h, q h = 1) (a b c : X) :
    |localCorrelation q s a b - localCorrelation q s a c| - localCorrelation q s b c ≤ 1 := by
  let pair := fun (x y : Bool) => if x = y then (-1 : ℝ) else 1
  have hpair (x y z : Bool) : |pair x y - pair x z| = 1 + pair y z := by
    cases x <;> cases y <;> cases z <;> norm_num [pair]
  change |(∑ h, q h * pair (s a h) (s b h)) - (∑ h, q h * pair (s a h) (s c h))| -
    (∑ h, q h * pair (s b h) (s c h)) ≤ 1
  apply sub_le_iff_le_add.mpr
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg (hq _), hpair, mul_add, mul_one,
    Finset.sum_add_distrib, hn]
  rfl

/-- The explicit noncoplanar directions have unit lengths and yield
the strict quantum Bell value 31/25. -/
theorem noncoplanar_example :
    ∃ a b c : Fin 3 → ℝ, (∑ i, a i ^ 2) = 1 ∧ (∑ i, b i ^ 2) = 1 ∧
      (∑ i, c i ^ 2) = 1 ∧
      (∀ r t : ℝ, a ≠ r • b + t • c) ∧
      |correlation a b - correlation a c| - correlation b c = 31 / 25 := by
  refine ⟨![0, 4/5, 3/5], ![1, 0, 0], ![3/5, 4/5, 0], ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · intro r t h
    have he := congrFun h (2 : Fin 3)
    norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  · norm_num [correlation_eq]

end QatlibQuantumEntanglement.Papers.HepBell09
