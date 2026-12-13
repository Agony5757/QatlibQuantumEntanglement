module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module

/-!
# The ordered-measurement identity underlying contextuality SOS bounds

ArXiv:2002.12216v3, §II, Eqs. (2)–(5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ContextSos20

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Op (I : Type*) := Matrix I I ℂ

/-- The two sign projections used by the first projective measurement. -/
noncomputable def signEffect (A : Op I) (b : Bool) : Op I :=
  if b then (1/2 : ℂ) • (1-A) else (1/2 : ℂ) • (1+A)

/-- The signed operator for sequentially measuring A and then B on a
system returned in its post-measurement state. -/
noncomputable def ordered (A B : Op I) : Op I :=
  signEffect A false * B * signEffect A false -
    signEffect A true * B * signEffect A true

/-- The two-order statistics are governed by a half anticommutator
in either order, without assuming the two operators commute. -/
theorem ordered_half_anticommutator (A B : Op I) :
    ordered A B = (1/2 : ℂ) • (A*B+B*A) := by
  simp only [ordered, signEffect, Bool.false_eq_true, ite_false, ite_true, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    mul_one, one_mul]
  module

/-- The sum of the two temporal order trace pairings is exactly the
anticommutator pairing of Eq. (4). -/
theorem sum_orders_trace (A B ρ : Op I) :
    (ρ * ordered A B).trace + (ρ * ordered B A).trace = (ρ * (A*B+B*A)).trace := by
  rw [← Matrix.trace_add, ← Matrix.mul_add, ordered_half_anticommutator,
    ordered_half_anticommutator, add_comm (B*A) (A*B), ← add_smul]
  have h : (1/2 : ℂ) + 1/2 = 1 := by norm_num
  rw [h, one_smul]

end QatlibQuantumEntanglement.Papers.ContextSos20
