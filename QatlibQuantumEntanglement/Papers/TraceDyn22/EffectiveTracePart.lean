module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite effective traces and the canonical commutator obstruction

ArXiv:2208.02209v1, effective projection and Eqs. (14)–(17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TraceDyn22

open Matrix

/-- Twice the effective component associated with a complex structure J. -/
def effectiveDouble {R : Type*} [Ring R] (J X : R) : R := X - J*X*J

/-- The effective component commutes with J when its square is minus one. -/
theorem effective_commutes {R : Type*} [Ring R] (J X : R) (hJ : J*J= -1) :
    J*effectiveDouble J X = effectiveDouble J X*J := by
  unfold effectiveDouble
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [show J*(J*(X*J)) = -(X*J) by rw [← mul_assoc,hJ,neg_mul,one_mul]]
  rw [show J*(X*(J*J)) = -(J*X) by rw [hJ,mul_neg,mul_one,mul_neg]]
  noncomm_ring

/-- A correction which anticommutes with J has zero effective component. -/
theorem effective_anticomm_zero {R : Type*} [Ring R] (J X : R) (hJ : J*J= -1)
    (h : J*X = -(X*J)) : effectiveDouble J X = 0 := by
  unfold effectiveDouble
  rw [h, neg_mul, mul_assoc, hJ, mul_neg, mul_one, neg_neg, sub_self]

/-- A nonempty finite complex matrix algebra cannot realize the
canonical commutator with identity on the right. -/
theorem no_finite_canonical_pair {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A B : Matrix I I ℂ) : A*B - B*A ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_one] at ht
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card I))) ht.symm

/-- The explicit affine score model in Eq. (17) exceeds its reference
value precisely when the real perturbation is positive. -/
theorem correction_threshold (p : ℝ) :
    2*Real.sqrt 2 < 2*Real.sqrt 2+p/Real.sqrt 2 ↔ 0 < p := by
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right hp]

end QatlibQuantumEntanglement.Papers.TraceDyn22
