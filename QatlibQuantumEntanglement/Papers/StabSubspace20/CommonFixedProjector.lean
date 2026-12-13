module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The projector onto a common finite stabilizer subspace

ArXiv:2012.01164v2, §III around Eq. (9), for finite commuting generators.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.StabSubspace20

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The projector onto the positive fixed space of an involutive generator. -/
noncomputable def positivePart (G : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 / 2 : ℂ) • (1 + G)

/-- Squaring the one-generator operator preserves it. -/
theorem positivePart_idempotent (G : Matrix I I ℂ) (hg : G * G = 1) :
    positivePart G * positivePart G = positivePart G := by
  simp only [positivePart, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hg, smul_add, smul_smul]
  module

/-- A vector is fixed by the one-generator projector precisely when it
is fixed by that generator. -/
theorem positivePart_fixed (G : Matrix I I ℂ) (v : I → ℂ) :
    positivePart G *ᵥ v = v ↔ G *ᵥ v = v := by
  simp only [positivePart, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    have h' := congrArg (fun w : I → ℂ => (2 : ℂ) • w) h
    calc
      _ = (2 : ℂ) • ((1 / 2 : ℂ) • (v + G *ᵥ v)) - v := by module
      _ = _ := by rw [h']; module
  · intro h
    rw [h]
    module

/-- The ordered product of pairwise commuting idempotents fixes precisely
the intersection of their individual fixed spaces. -/
theorem common_fixed (ps : List (Matrix I I ℂ)) (hc : ps.Pairwise Commute)
    (hi : ∀ P ∈ ps, P * P = P) (v : I → ℂ) :
    ps.prod *ᵥ v = v ↔ ∀ P ∈ ps, P *ᵥ v = v := by
  induction ps with
  | nil => simp
  | cons P rest ih =>
    obtain ⟨hP, hr⟩ := List.pairwise_cons.mp hc
    have hrest : ∀ Q ∈ rest, Q * Q = Q := fun Q h => hi Q (List.mem_cons_of_mem P h)
    have hp : P * P = P := hi P (by simp)
    have hcomm : Commute P rest.prod := Commute.list_prod_right rest P hP
    rw [List.prod_cons]
    constructor
    · intro h
      have hpv : P *ᵥ v = v := by
        calc
          _ = P *ᵥ ((P * rest.prod) *ᵥ v) := by rw [h]
          _ = ((P * P) * rest.prod) *ᵥ v := by rw [Matrix.mulVec_mulVec, mul_assoc]
          _ = v := by rw [hp, h]
      have hrv : rest.prod *ᵥ v = v := by
        calc
          _ = rest.prod *ᵥ (P *ᵥ v) := by rw [hpv]
          _ = (P * rest.prod) *ᵥ v := by rw [Matrix.mulVec_mulVec, ← hcomm.eq]
          _ = v := h
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hrQ
      · exact hpv
      · exact (ih hr hrest).mp hrv Q hrQ
    · intro h
      have hpv : P *ᵥ v = v := h P (by simp)
      have hrv : rest.prod *ᵥ v = v := (ih hr hrest).mpr fun Q hQ =>
        h Q (List.mem_cons_of_mem P hQ)
      rw [← Matrix.mulVec_mulVec, hrv, hpv]

end QatlibQuantumEntanglement.Papers.StabSubspace20
