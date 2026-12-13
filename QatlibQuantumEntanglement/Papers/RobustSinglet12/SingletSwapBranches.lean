module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The local swap-isometry branches in the singlet proof

ArXiv:1203.2976v1, Theorem 1, Eqs. (3)–(8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RobustSinglet12

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Op (I : Type*) := Matrix I I ℂ

/-- The two local extraction branches obtained by measuring the
Z sign and correcting the negative branch with X. -/
noncomputable def branch (X Z : Op I) (n : Bool) : Op I :=
  if n then X * ((1/2 : ℂ) • (1-Z)) else (1/2 : ℂ) • (1+Z)

/-- The local branch Gram operators sum exactly to the identity. -/
theorem branch_complete (X Z : Op I) (hX : Xᴴ * X = 1) (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) :
    (∑ n, (branch X Z n)ᴴ * branch X Z n) = 1 := by
  simp only [Fintype.sum_bool, branch, Bool.false_eq_true, ite_false, ite_true,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hZ, Complex.star_def, map_div₀,
    map_one, map_ofNat]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, hX,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, mul_one, one_mul, hZZ]
  module

/-- A mismatched branch factors through the difference of Alice's and
Bob's Z observables. This is the exact finite operator step used to
control that branch by the matching error. -/
theorem mismatched_branch_factors (A B : Op I) (hA : A * A = 1) :
    (1+A)*(1-B) = (1+A)*(A-B) := by
  simp only [Matrix.add_mul, Matrix.mul_sub, one_mul, mul_one, hA]
  module

end QatlibQuantumEntanglement.Papers.RobustSinglet12
