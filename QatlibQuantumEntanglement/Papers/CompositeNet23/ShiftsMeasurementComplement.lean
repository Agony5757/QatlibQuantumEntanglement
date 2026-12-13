module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The exact finite Shifts measurement and its complementary projection

ArXiv:2301.11409v2, Eqs. (2)–(3). Phases are chosen real, as in the
displayed three-qubit product basis.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CompositeNet23

open Matrix
open scoped Kronecker

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℝ
abbrev Triple := Fin 2 × (Fin 2 × Fin 2)

def pZero : Qubit := !![1,0;0,0]
def pOne : Qubit := !![0,0;0,1]
noncomputable def pPlus : Qubit := !![1/2,1/2;1/2,1/2]
noncomputable def pMinus : Qubit := !![1/2,-1/2;-1/2,1/2]

/-- The four actual product effects of the Shifts family (2). -/
noncomputable def shifts : Fin 4 → Matrix Triple Triple ℝ :=
  ![pZero ⊗ₖ (pOne ⊗ₖ pPlus), pPlus ⊗ₖ (pZero ⊗ₖ pOne),
    pOne ⊗ₖ (pPlus ⊗ₖ pZero), pMinus ⊗ₖ (pMinus ⊗ₖ pMinus)]

private theorem factors :
    pZero*pZero = pZero ∧ pOne*pOne = pOne ∧ pPlus*pPlus = pPlus ∧ pMinus*pMinus = pMinus ∧
    pZero*pOne = 0 ∧ pOne*pZero = 0 ∧ pPlus*pMinus = 0 ∧ pMinus*pPlus = 0 := by
  repeat' constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pZero, pOne, pPlus, pMinus, Matrix.mul_apply, Fin.sum_univ_two]

/-- The four listed product effects are pairwise orthogonal idempotents. -/
theorem shifts_mul (i j : Fin 4) : shifts i * shifts j = if i = j then shifts i else 0 := by
  obtain ⟨h0,h1,hp,hm,h01,h10,hpm,hmp⟩ := factors
  fin_cases i <;> fin_cases j <;>
    simp [shifts, ← Matrix.mul_kronecker_mul, h0, h1, hp, hm, h01, h10, hpm, hmp]

/-- The complementary fifth effect of Eq. (3). -/
noncomputable def complement : Matrix Triple Triple ℝ := 1 - ∑ i, shifts i

/-- Summing the exact orthogonal effects and subtracting from the identity
gives an idempotent complementary operator of trace four. -/
theorem complement_idempotent : complement * complement = complement := by
  let S := ∑ i, shifts i
  have hS : S*S=S := by
    dsimp [S]
    simp only [Matrix.sum_mul, Matrix.mul_sum, shifts_mul]
    simp
  change (1-S)*(1-S) = 1-S
  calc
    _ = 1-S-S+S*S := by noncomm_ring
    _ = _ := by rw [hS, sub_add_cancel]

/-- The complementary effect is positive as a symmetric idempotent. -/
theorem complement_pos : complement.PosSemidef := by
  have hlocal : pZeroᴴ = pZero ∧ pOneᴴ = pOne ∧ pPlusᴴ = pPlus ∧ pMinusᴴ = pMinus := by
    repeat' constructor
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pZero, pOne, pPlus, pMinus, Matrix.conjTranspose_apply]
  obtain ⟨h0,h1,hp,hm⟩ := hlocal
  have hs (i : Fin 4) : (shifts i)ᴴ = shifts i := by
    fin_cases i
    · change (pZero ⊗ₖ (pOne ⊗ₖ pPlus))ᴴ = pZero ⊗ₖ (pOne ⊗ₖ pPlus)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, h0, h1, hp]
    · change (pPlus ⊗ₖ (pZero ⊗ₖ pOne))ᴴ = pPlus ⊗ₖ (pZero ⊗ₖ pOne)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hp, h0, h1]
    · change (pOne ⊗ₖ (pPlus ⊗ₖ pZero))ᴴ = pOne ⊗ₖ (pPlus ⊗ₖ pZero)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, h1, hp, h0]
    · change (pMinus ⊗ₖ (pMinus ⊗ₖ pMinus))ᴴ = pMinus ⊗ₖ (pMinus ⊗ₖ pMinus)
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, hm]
  have hc : complementᴴ = complement := by
    rw [complement, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    simp only [hs]
  simpa only [hc, complement_idempotent] using (Matrix.posSemidef_conjTranspose_mul_self complement)

/-- The complementary effect has the exact four-dimensional trace. -/
theorem complement_trace : complement.trace = 4 := by
  have h0 : pZero.trace = 1 := by norm_num [pZero, Matrix.trace, Fin.sum_univ_two]
  have h1 : pOne.trace = 1 := by norm_num [pOne, Matrix.trace, Fin.sum_univ_two]
  have hp : pPlus.trace = 1 := by norm_num [pPlus, Matrix.trace, Fin.sum_univ_two]
  have hm : pMinus.trace = 1 := by norm_num [pMinus, Matrix.trace, Fin.sum_univ_two]
  have htrace (i : Fin 4) : (shifts i).trace = 1 := by
    fin_cases i <;> simp [shifts, Matrix.trace_kronecker, h0, h1, hp, hm]
  norm_num [complement, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_one, htrace]

end QatlibQuantumEntanglement.Papers.CompositeNet23
