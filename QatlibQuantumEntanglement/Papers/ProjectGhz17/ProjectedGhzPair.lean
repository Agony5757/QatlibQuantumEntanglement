module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projection of an ideal multipartite GHZ reference to two parties

ArXiv:1707.06534v2, §III and Theorem 1. The finite amplitude formula
also applies to arbitrary real outcome vectors on the projected parties.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ProjectGhz17

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The ideal generalized GHZ amplitudes on the auxiliary parties and
the two retained parties. -/
noncomputable def fullAmplitude (a b : ℝ) (g : J → Bool) : Bool → Bool → ℝ
  | false, false => if g = (fun _ => false) then a else 0
  | true, true => if g = (fun _ => true) then b else 0
  | _, _ => 0

/-- Projection against a product of chosen auxiliary outcome vectors. -/
noncomputable def projected (a b : ℝ) (v : J → Bool → ℝ) (x y : Bool) : ℝ :=
  ∑ g : J → Bool, (∏ i, v i (g i)) * fullAmplitude a b g x y

/-- The projected vector has precisely the two matching-bit amplitudes,
each multiplied by the corresponding product of auxiliary coordinates. -/
theorem projected_eq (a b : ℝ) (v : J → Bool → ℝ) (x y : Bool) :
    projected a b v x y =
      if x = y then (∏ i, v i x) * (if x then b else a) else 0 := by
  cases x <;> cases y <;> simp [projected, fullAmplitude, mul_ite]

/-- Selecting the positive X outcome at all auxiliary parties preserves
the target coefficient ratio and supplies one common amplitude factor. -/
theorem all_plus_eq (a b : ℝ) (x y : Bool) :
    projected a b (fun _ : J => fun _ => (Real.sqrt 2)⁻¹) x y =
      ((Real.sqrt 2)⁻¹)^Fintype.card J *
        (if x = y then (if x then b else a) else 0) := by
  rw [projected_eq]
  simp [mul_ite]

/-- If the original GHZ coefficients are normalized, the all-positive
projection has exactly the squared amplitude factor as its probability. -/
theorem all_plus_mass (a b : ℝ) (h : a^2+b^2=1) :
    (∑ x : Bool, ∑ y : Bool,
      projected a b (fun _ : J => fun _ => (Real.sqrt 2)⁻¹) x y ^ 2) =
        ((Real.sqrt 2)⁻¹ ^ Fintype.card J) ^ 2 := by
  simp only [Fintype.sum_bool, all_plus_eq]
  norm_num
  rw [mul_pow, mul_pow, ← mul_add, add_comm (b^2), h, mul_one, inv_pow]

end QatlibQuantumEntanglement.Papers.ProjectGhz17
