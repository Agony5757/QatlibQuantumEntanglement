module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The finite temporal correlator and its anticommutator

ArXiv:2007.00458v2, Eqs. (2.3)–(2.6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TemporalSqueez20

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sign is negative precisely when the outcome bit is true. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- The outcome operator from a signed binary observation. -/
noncomputable def outcome (A : Matrix I I ℂ) (a : Bool) : Matrix I I ℂ :=
  (1/2 : ℂ) • (1 + sign a • A)

/-- The joint event of two successive observations under the Lüders update. -/
noncomputable def joint (ρ A B : Matrix I I ℂ) (a b : Bool) : ℂ :=
  (ρ * (outcome A a * outcome B b * outcome A a)).trace

/-- The signed sum of the four joint events. -/
noncomputable def temporal (ρ A B : Matrix I I ℂ) : ℂ :=
  joint ρ A B false false - joint ρ A B false true -
    joint ρ A B true false + joint ρ A B true true

private theorem raw (A B : Matrix I I ℂ) :
    (1+A)*(1+B)*(1+A) - (1+A)*(1-B)*(1+A) -
    (1-A)*(1+B)*(1-A) + (1-A)*(1-B)*(1-A) = (4:ℂ) • (A*B+B*A) := by
  simp only [show (4:ℂ)=2+2 by norm_num, add_smul, two_smul]
  noncomm_ring

/-- The temporal data give the anticommutator expectation, including
when the two ordered observables fail to commute. -/
theorem temporal_eq (ρ A B : Matrix I I ℂ) :
    temporal ρ A B = (1/2 : ℂ) * (ρ * (A*B+B*A)).trace := by
  have h := congrArg (fun C : Matrix I I ℂ => (ρ*C).trace) (raw A B)
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  simp only [temporal,joint,outcome,sign,ite_true,ite_false, Bool.false_eq_true,
    one_smul, neg_one_smul, ← sub_eq_add_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul]
  linear_combination (1/8 : ℂ) * h

/-- The resulting signed correlator is symmetric in the two
chronological orderings. -/
theorem temporal_swap (ρ A B : Matrix I I ℂ) :
    temporal ρ A B = temporal ρ B A := by rw [temporal_eq, temporal_eq, add_comm (A*B) (B*A)]

/-- Hermitian observations and state give a real temporal correlator
even when the individual matrix products are non-Hermitian. -/
theorem temporal_im_eq_zero (ρ A B : Matrix I I ℂ) (hρ : ρ.IsHermitian)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (temporal ρ A B).im = 0 := by
  let C := A*B+B*A
  have hC : Cᴴ = C := by simp [C, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA.eq, hB.eq, add_comm]
  have hc : star (ρ*C).trace = (ρ*C).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hC, hρ.eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hc
  rw [Complex.star_def, Complex.conj_im] at hi
  rw [temporal_eq]
  change ((1/2:ℂ)*(ρ*C).trace).im = 0
  norm_num [Complex.mul_im,Complex.div_re,Complex.div_im]
  linarith

end QatlibQuantumEntanglement.Papers.TemporalSqueez20
