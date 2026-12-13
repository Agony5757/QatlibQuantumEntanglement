module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Ideal computational-basis tests for finite real gates and circuits

ArXiv:quant-ph/0512111v1, §III, real transformations and the ideal
projector transition used by the gate test.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CircuitSelf05

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The finite computational basis projector for the chosen input. -/
noncomputable def basisProjector (i : I) : Matrix I I ℝ :=
  Matrix.diagonal (fun k => if k = i then 1 else 0)

/-- The state's ideal real gate evolution in the projector experiment. -/
def conjugate (G X : Matrix I I ℝ) : Matrix I I ℝ := G * X * G.transpose

/-- The output probability for a basis input is the square of the actual
real circuit matrix entry. -/
theorem transition_square (G : Matrix I I ℝ) (i j : I) :
    (conjugate G (basisProjector i)) j j = (G j i)^2 := by
  rw [conjugate, Matrix.mul_apply]
  simp [basisProjector, Matrix.mul_diagonal, Matrix.transpose_apply, mul_ite, ite_mul, pow_two]

omit [DecidableEq I] in
/-- Successive ideal real gate evolutions use the ordinary matrix product. -/
theorem conjugate_compose (G H X : Matrix I I ℝ) :
    conjugate G (conjugate H X) = conjugate (G * H) X := by
  simp only [conjugate, Matrix.transpose_mul]
  noncomm_ring

/-- An orthogonal real gate preserves the trace of the finite state operator. -/
theorem orthogonal_trace (G X : Matrix I I ℝ) (h : G.transpose * G = 1) :
    (conjugate G X).trace = X.trace := by
  unfold conjugate
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- A finite composed real circuit is orthogonal when every gate is orthogonal. -/
theorem circuit_orthogonal (gates : List (Matrix I I ℝ))
    (h : ∀ G ∈ gates, G.transpose * G = 1) :
    gates.prod.transpose * gates.prod = 1 := by
  induction gates with
  | nil => simp
  | cons G rest ih =>
    have hG : G.transpose * G = 1 := h G (by simp)
    have hr : rest.prod.transpose * rest.prod = 1 :=
      ih (fun M hM => h M (List.mem_cons_of_mem G hM))
    simp only [List.prod_cons, Matrix.transpose_mul]
    calc
      _ = rest.prod.transpose * (G.transpose * G) * rest.prod := by noncomm_ring
      _ = _ := by rw [hG, Matrix.mul_one, hr]

end QatlibQuantumEntanglement.Papers.CircuitSelf05
