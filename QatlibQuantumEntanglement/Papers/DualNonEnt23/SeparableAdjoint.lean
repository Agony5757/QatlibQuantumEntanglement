module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Trace adjoint of a finite-dimensional Kraus map

ArXiv:2307.11008v2, Eq. (6): the Heisenberg-picture adjoint used to impose the separable
measurement condition on dually non-entangling operations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DualNonEnt23

open Matrix

/-- Schrödinger action of one Kraus operator. -/
def krausChannel {I : Type*} [Fintype I] (A Y : Matrix I I ℂ) : Matrix I I ℂ := A * Y * Aᴴ

/-- Heisenberg action of the adjoint Kraus operator. -/
def krausAdjoint {I : Type*} [Fintype I] (A X : Matrix I I ℂ) : Matrix I I ℂ := Aᴴ * X * A

/-- Trace-pairing identity `Tr X Λ(Y) = Tr Λ†(X) Y` for every finite square matrix. -/
theorem trace_kraus_adjoint {I : Type*} [Fintype I] (A X Y : Matrix I I ℂ) :
    (X * krausChannel A Y).trace = (krausAdjoint A X * Y).trace := by
  unfold krausChannel krausAdjoint
  simp only [Matrix.mul_assoc]
  calc
    (X * (A * (Y * Aᴴ))).trace = ((A * (Y * Aᴴ)) * X).trace := Matrix.trace_mul_comm _ _
    _ = ((Aᴴ * X) * (A * Y)).trace := by
      rw [show A * (Y * Aᴴ) * X = (A * Y) * (Aᴴ * X) by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
    _ = (Aᴴ * (X * (A * Y))).trace := by simp only [Matrix.mul_assoc]

/-- The adjoint of a sum of two Kraus actions is the sum of their adjoints. -/
theorem trace_two_kraus_adjoint {I : Type*} [Fintype I] (A B X Y : Matrix I I ℂ) :
    (X * (krausChannel A Y + krausChannel B Y)).trace =
      ((krausAdjoint A X + krausAdjoint B X) * Y).trace := by
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add,
    trace_kraus_adjoint, trace_kraus_adjoint]

end QatlibQuantumEntanglement.Papers.DualNonEnt23
