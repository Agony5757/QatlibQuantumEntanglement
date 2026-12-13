module

public import QatlibQuantumEntanglement.Papers.PptBell99.PptChsh
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Anticommuting finite CHSH observables

The CHSH square used in arXiv:1512.00223v3 and the exact norm in the
finite subcase of two anticommuting pairs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RandomChsh15

open Matrix
open QatlibQuantumEntanglement.Papers.PptBell99
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem commutator_square {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hx : X * X = 1) (hy : Y * Y = 1) (h : Y * X = -(X * Y)) :
    (X * Y - Y * X) * (X * Y - Y * X) = (-4 : ℂ) • 1 := by
  have hprod : (X * Y) * (X * Y) = -1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y X Y, h]
    simp only [neg_mul, Matrix.mul_assoc, hy, mul_one, mul_neg, hx]
  have hc : X * Y - Y * X = (2 : ℂ) • (X * Y) := by
    rw [h, sub_neg_eq_add, two_smul]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, smul_neg, ← neg_smul]
  norm_num

/-- With two anticommuting pairs, the fourth power collapses to
eight times the square of the CHSH operator. -/
theorem chsh_fourth_eq (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ)
    (hx : X * X = 1) (hx' : X' * X' = 1) (hy : Y * Y = 1) (hy' : Y' * Y' = 1)
    (hX : X' * X = -(X * X')) (hY : Y' * Y = -(Y * Y')) :
    (chsh X X' Y Y' * chsh X X' Y Y') * (chsh X X' Y Y' * chsh X X' Y Y') =
      (8 : ℂ) • (chsh X X' Y Y' * chsh X X' Y Y') := by
  let D := (X * X' - X' * X) ⊗ₖ (Y * Y' - Y' * Y)
  have hD : D * D = (16 : ℂ) • 1 := by
    dsimp only [D]
    rw [← mul_kronecker_mul, commutator_square X X' hx hx' hX, commutator_square Y Y' hy hy' hY,
      smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    norm_num
  rw [chsh_square X X' Y Y' hx hx' hy hy']
  change ((4 : ℂ) • 1 - D) * ((4 : ℂ) • 1 - D) = (8 : ℂ) • ((4 : ℂ) • 1 - D)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, smul_smul, smul_sub, hD]
  module

/-- Anticommuting Hermitian involutions on each nonempty finite side
give the exact operator norm 2√2. -/
theorem chsh_norm_eq_of_anticommute [Nonempty A] [Nonempty B]
    (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ)
    (hXh : X.IsHermitian) (hXh' : X'.IsHermitian) (hYh : Y.IsHermitian) (hYh' : Y'.IsHermitian)
    (hx : X * X = 1) (hx' : X' * X' = 1) (hy : Y * Y = 1) (hy' : Y' * Y' = 1)
    (hX : X' * X = -(X * X')) (hY : Y' * Y = -(Y * Y')) :
    ‖chsh X X' Y Y'‖ = 2 * Real.sqrt 2 := by
  let C := chsh X X' Y Y'
  have hC : Cᴴ = C := by
    simp only [C, chsh, conjTranspose_add, conjTranspose_sub, conjTranspose_kronecker,
      hXh.eq, hXh'.eq, hYh.eq, hYh'.eq]
  have hs : (C * C)ᴴ = C * C := by rw [conjTranspose_mul, hC]
  have hn : (C * C).trace = (4 : ℂ) * (Fintype.card (A × B) : ℂ) := by
    change (chsh X X' Y Y' * chsh X X' Y Y').trace = _
    rw [chsh_square X X' Y Y' hx hx' hy hy']
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_kronecker,
      Matrix.trace_mul_comm X' X, smul_eq_mul]
  have hcard : (Fintype.card (A × B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hne : C * C ≠ 0 := by
    intro hz
    rw [hz, Matrix.trace_zero] at hn
    exact (mul_ne_zero (by norm_num) hcard) hn.symm
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self (C * C)
  rw [hs, chsh_fourth_eq X X' Y Y' hx hx' hy hy' hX hY] at hnorm
  rw [norm_smul] at hnorm
  norm_num at hnorm
  have h8 : ‖C * C‖ = 8 := by
    have hf : ‖C * C‖ * (‖C * C‖ - 8) = 0 := by nlinarith only [hnorm]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (norm_ne_zero_iff.mpr hne))
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self C
  rw [hC, h8, ← sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

end QatlibQuantumEntanglement.Papers.RandomChsh15
