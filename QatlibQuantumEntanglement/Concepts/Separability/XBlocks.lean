module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-dimensional antidiagonal blocks and partial transpose
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.XBlocks

open Matrix
open scoped ComplexOrder MatrixOrder

/-- A Hermitian two-dimensional block with real diagonal. -/
def pairBlock (a d : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), z; star z, (d : ℂ)]

/-- The exact closed PSD criterion, including vanishing diagonal entries. -/
theorem pairBlock_posSemidef_iff (a d : ℝ) (z : ℂ) :
    (pairBlock a d z).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d := by
  constructor
  · intro h
    have ha := h.diag_nonneg (i := (0 : Fin 2))
    have hd := h.diag_nonneg (i := (1 : Fin 2))
    change 0 ≤ (a : ℂ) at ha
    change 0 ≤ (d : ℂ) at hd
    have hdet := h.det_nonneg
    rw [pairBlock, Matrix.det_fin_two_of, Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real] at hdet
    exact ⟨Complex.zero_le_real.mp ha, Complex.zero_le_real.mp hd, sub_nonneg.mp hdet⟩
  · rintro ⟨ha, hd, hz⟩
    by_cases ha0 : a = 0
    · subst a
      have hz0 : z = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using hz) (Complex.normSq_nonneg z))
      subst z
      have heq : pairBlock 0 d 0 = Matrix.diagonal (fun i : Fin 2 => if i = 0 then 0 else (d : ℂ)) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pairBlock]
      rw [heq]
      exact Matrix.PosSemidef.diagonal fun i => by
        split
        · exact le_rfl
        · exact Complex.zero_le_real.mpr hd
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let r := d - Complex.normSq z / a
      have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hap).mpr (by simpa [mul_comm] using hz))
      let v : Fin 2 → ℂ := fun i => if i = 0 then (a : ℂ) else star z
      have hv := (Matrix.posSemidef_vecMulVec_self_star v).smul
        (a := ((a⁻¹ : ℝ) : ℂ)) (Complex.zero_le_real.mpr (inv_nonneg.mpr ha))
      have hD : (Matrix.diagonal (fun i : Fin 2 => if i = 0 then 0 else (r : ℂ))).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => by
          split
          · exact le_rfl
          · exact Complex.zero_le_real.mpr hr
      have heq : pairBlock a d z = ((a⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v) +
          Matrix.diagonal (fun i : Fin 2 => if i = 0 then 0 else (r : ℂ)) := by
        have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pairBlock, v, Matrix.smul_apply, Matrix.vecMulVec_apply, r,
            ← Complex.mul_conj, mul_comm] <;>
          field_simp [haC]
        all_goals ring
      rw [heq]
      exact hv.add hD

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Positivity is checked in each two-dimensional block. -/
theorem blockDiagonal_posSemidef_iff (M : J → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.blockDiagonal M).PosSemidef ↔ ∀ j, (M j).PosSemidef := by
  constructor
  · intro h j
    have hs := h.submatrix (fun i : Fin 2 => (i, j))
    have hsub : (Matrix.blockDiagonal M).submatrix (fun i : Fin 2 => (i, j))
        (fun i : Fin 2 => (i, j)) = M j := by ext; simp [Matrix.blockDiagonal]
    rwa [hsub] at hs
  · intro h
    choose C hC using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h j).nonneg
    have hM (j : J) : M j = (C j)ᴴ * C j := hC j
    have heq : M = fun j => (C j)ᴴ * C j := funext hM
    rw [heq, Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _

section AntidiagonalPairs

open Qatlib.Foundations.PPTMatrix.OperatorCones

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Order every pair by its first-factor-zero coordinate. -/
def pairedLabel (e : B ≃ B) : (Fin 2 × B) ≃ (Fin 2 × B) where
  toFun p := if p.1 = 0 then p else (p.1, e p.2)
  invFun p := if p.1 = 0 then p else (p.1, e.symm p.2)
  left_inv p := by rcases p with ⟨i,b⟩; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨i,b⟩; fin_cases i <;> simp

/-- An X-state on a qubit and a finite system. Choosing the lower index
reversal for e gives the antidiagonal in the usual lexicographic basis. -/
def xState (e : B ≃ B) (a d : B → ℝ) (z : B → ℂ) : Matrix (Fin 2 × B) (Fin 2 × B) ℂ :=
  (Matrix.blockDiagonal fun b => pairBlock (a b) (d b) (z b)).submatrix
    (pairedLabel e).symm (pairedLabel e).symm

/-- The separate positivity tests on every antidiagonal pair. -/
theorem xState_posSemidef_iff (e : B ≃ B) (a d : B → ℝ) (z : B → ℂ) :
    (xState e a d z).PosSemidef ↔ ∀ b, 0 ≤ a b ∧ 0 ≤ d b ∧ Complex.normSq (z b) ≤ a b * d b := by
  rw [xState, Matrix.posSemidef_submatrix_equiv, blockDiagonal_posSemidef_iff]
  exact forall_congr' fun b => pairBlock_posSemidef_iff (a b) (d b) (z b)

omit [Fintype B] in
theorem partialTranspose_xState (e : B ≃ B) (he : Function.Involutive e)
    (a d : B → ℝ) (z : B → ℂ) :
    partialTransposeRef (xState e a d z) = xState e a d (fun b => star (z (e b))) := by
  have hsymm (b : B) : e.symm b = e b := e.symm_apply_eq.mpr (he b).symm
  ext ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;>
    simp [xState, pairedLabel, pairBlock, Matrix.blockDiagonal_apply, Matrix.submatrix_apply,
      hsymm, e.apply_eq_iff_eq, eq_comm]
  all_goals
    have hflip : v = e u ↔ u = e v := by
      constructor <;> intro hb
      · rw [hb, he u]
      · rw [hb, he v]
    simp [hflip, he u]

end AntidiagonalPairs

end QatlibQuantumEntanglement.Concepts.Separability.XBlocks
