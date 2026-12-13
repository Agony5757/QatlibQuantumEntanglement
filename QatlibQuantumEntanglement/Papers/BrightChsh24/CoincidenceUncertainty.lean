module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coincidence correlation and count uncertainty

The ratio and the count-level propagation of error of arXiv:2410.23689v1,
Eqs. (2) and (7).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BrightChsh24

/-- Correlation with the sign convention of Eq. (2). -/
noncomputable def correlation (parallel opposite : ℝ) : ℝ :=
  (parallel - opposite) / (parallel + opposite)

/-- Varying parallel counts with the opposite counts fixed gives the
first partial derivative of the measured correlation. -/
theorem hasDerivAt_parallel (p m : ℝ) (h : p + m ≠ 0) :
    HasDerivAt (fun x => correlation x m) (2 * m / (p + m) ^ 2) p := by
  have hd := ((hasDerivAt_id p).sub (hasDerivAt_const p m)).div
    ((hasDerivAt_id p).add (hasDerivAt_const p m)) h
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply, Pi.sub_apply, id_eq, sub_zero, add_zero, one_mul, mul_one]
    field_simp
    ring

/-- The second partial derivative has the opposite sign and uses the
parallel count as its numerator. -/
theorem hasDerivAt_opposite (p m : ℝ) (h : p + m ≠ 0) :
    HasDerivAt (correlation p) (-2 * p / (p + m) ^ 2) m := by
  have hd := ((hasDerivAt_const m p).sub (hasDerivAt_id m)).div
    ((hasDerivAt_const m p).add (hasDerivAt_id m)) h
  convert hd using 1
  · rfl
  · simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_sub, zero_add, mul_one]
    field_simp
    ring

/-- The squared propagated error under independent count variances
given by a common coefficient squared times the corresponding count. -/
noncomputable def propagatedVariance (α p m : ℝ) : ℝ :=
  (2 * m / (p + m) ^ 2) ^ 2 * (α ^ 2 * p) +
    (-2 * p / (p + m) ^ 2) ^ 2 * (α ^ 2 * m)

/-- The two derivative contributions simplify to the count-level
form of the uncertainty in Eq. (7). -/
theorem propagatedVariance_eq (α p m : ℝ) (h : p + m ≠ 0) :
    propagatedVariance α p m = α ^ 2 * ((p + m) ^ 2 - (p - m) ^ 2) / (p + m) ^ 3 := by
  unfold propagatedVariance
  field_simp
  ring

/-- At fixed count ratio and noise coefficient, multiplying all
counts by a positive factor divides the propagated variance by it. -/
theorem propagatedVariance_rescale (α p m t : ℝ) (h : p + m ≠ 0) (ht : 0 < t) :
    propagatedVariance α (t * p) (t * m) = propagatedVariance α p m / t := by
  have hs : t * p + t * m ≠ 0 := by rw [← mul_add]; exact mul_ne_zero ht.ne' h
  rw [propagatedVariance_eq α _ _ hs, propagatedVariance_eq α _ _ h]
  rw [← mul_add, ← mul_sub]
  field_simp

end QatlibQuantumEntanglement.Papers.BrightChsh24
