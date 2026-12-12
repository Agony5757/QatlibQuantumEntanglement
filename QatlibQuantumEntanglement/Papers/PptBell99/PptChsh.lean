module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The bipartite PPT bound for CHSH

Werner and Wolf, arXiv:quant-ph/9910063v1, the bipartite specialization
of Eqs. (13)–(15), with CHSH normalized to classical bound two.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptBell99

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder Kronecker

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- CHSH with the conventional classical bound two. -/
def chsh (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  X ⊗ₖ (Y + Y') + X' ⊗ₖ (Y - Y')

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem kronecker_neg_right (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem kronecker_neg_left (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem kronecker_sub_left (X X' : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (X - X') ⊗ₖ Y = X ⊗ₖ Y - X' ⊗ₖ Y := by
  ext i j
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- The commutator term is the only nonconstant contribution to the square. -/
theorem chsh_square (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ)
    (hx : X * X = 1) (hx' : X' * X' = 1)
    (hy : Y * Y = 1) (hy' : Y' * Y' = 1) :
    chsh X X' Y Y' * chsh X X' Y Y' =
      (4 : ℂ) • 1 - (X * X' - X' * X) ⊗ₖ (Y * Y' - Y' * Y) := by
  have hplus : (Y + Y') * (Y + Y') + (Y - Y') * (Y - Y') = (4 : ℂ) • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, hy, hy']
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
    abel
  have hcross : (Y + Y') * (Y - Y') = -(Y * Y' - Y' * Y) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, hy, hy']
    abel
  have hcross' : (Y - Y') * (Y + Y') = Y * Y' - Y' * Y := by
    simp only [Matrix.mul_add, Matrix.sub_mul, hy, hy']
    abel
  have hdiag : (1 : Matrix A A ℂ) ⊗ₖ ((Y + Y') * (Y + Y')) +
      (1 : Matrix A A ℂ) ⊗ₖ ((Y - Y') * (Y - Y')) = (4 : ℂ) • 1 := by
    rw [← Matrix.kronecker_add, hplus, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  unfold chsh
  rw [Matrix.add_mul, Matrix.mul_add (X ⊗ₖ (Y + Y')), Matrix.mul_add (X' ⊗ₖ (Y - Y'))]
  simp only [← Matrix.mul_kronecker_mul, hx, hx', hcross, hcross']
  rw [kronecker_neg_right, kronecker_sub_left, ← hdiag]
  abel

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem pt_kronecker (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTransposeRef (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y := rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The CHSH operator under the reference partial transpose. -/
theorem partialTranspose_chsh (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ) :
    partialTransposeRef (chsh X X' Y Y') = chsh Xᵀ (X'ᵀ) Y Y' := rfl

/-- The square contributions on the two PPT slices cancel the
commutator, the bipartite case of the averaging in Eq. (15). -/
theorem chsh_square_add_pt_square (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ)
    (hx : X * X = 1) (hx' : X' * X' = 1)
    (hy : Y * Y = 1) (hy' : Y' * Y' = 1) :
    chsh X X' Y Y' * chsh X X' Y Y' +
      partialTransposeRef (chsh Xᵀ (X'ᵀ) Y Y' * chsh Xᵀ (X'ᵀ) Y Y') =
        (8 : ℂ) • 1 := by
  have hXt : Xᵀ * Xᵀ = 1 := by rw [← Matrix.transpose_mul, hx, Matrix.transpose_one]
  have hXt' : X'ᵀ * X'ᵀ = 1 := by rw [← Matrix.transpose_mul, hx', Matrix.transpose_one]
  rw [chsh_square X X' Y Y' hx hx' hy hy', chsh_square Xᵀ (X'ᵀ) Y Y' hXt hXt' hy hy']
  have heq :
      partialTransposeRef ((4 : ℂ) • 1 - (Xᵀ * X'ᵀ - X'ᵀ * Xᵀ) ⊗ₖ (Y * Y' - Y' * Y)) =
        (4 : ℂ) • 1 + (X * X' - X' * X) ⊗ₖ (Y * Y' - Y' * Y) := by
    have hptOne : partialTransposeRef (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp [Matrix.one_apply, Prod.mk.injEq, eq_comm (a := j)]
    change (4 : ℂ) • partialTransposeRef (1 : Matrix (A × B) (A × B) ℂ) -
      partialTransposeRef ((Xᵀ * X'ᵀ - X'ᵀ * Xᵀ) ⊗ₖ (Y * Y' - Y' * Y)) = _
    have hcomm : X' * X - X * X' = -(X * X' - X' * X) := by abel
    rw [hptOne, pt_kronecker, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hcomm, kronecker_neg_left, sub_neg_eq_add]
  rw [heq, show (8 : ℂ) = 4 + 4 by norm_num, add_smul]
  abel

private theorem density_variance {I : Type*} [Fintype I] [DecidableEq I]
    (ρ S : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hS : S.IsHermitian) :
    (ρ * S).trace.re ^ 2 ≤ (ρ * (S * S)).trace.re := by
  let b := (ρ * S).trace.re
  let T := S - (b : ℂ) • 1
  have hT : Tᴴ = T := by
    simp [T, Matrix.conjTranspose_sub, hS.eq, Matrix.conjTranspose_smul]
  have hpsd : (T * T).PosSemidef := by
    simpa only [hT] using Matrix.posSemidef_conjTranspose_mul_self T
  have hp := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ hpsd)).1
  change 0 ≤ (ρ * ((S - (b : ℂ) • 1) * (S - (b : ℂ) • 1))).trace.re at hp
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ht, Complex.sub_re,
    Complex.re_ofReal_mul, mul_one] at hp
  change 0 ≤ (ρ * (S * S)).trace.re - b * b - b * (b - b) at hp
  simpa only [sub_self, mul_zero, sub_zero, pow_two, sub_nonneg] using hp

/-- The ordinary CHSH value of any trace-one PPT state is at most two in
absolute value for finite Hermitian involutive observables. -/
theorem chsh_ppt_bound (X X' : Matrix A A ℂ) (Y Y' : Matrix B B ℂ)
    (hX : X.IsHermitian) (hX' : X'.IsHermitian) (hY : Y.IsHermitian) (hY' : Y'.IsHermitian)
    (hx : X * X = 1) (hx' : X' * X' = 1) (hy : Y * Y = 1) (hy' : Y' * Y' = 1)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef)
    (hρPT : (partialTransposeRef ρ).PosSemidef) (ht : ρ.trace = 1) :
    |(ρ * chsh X X' Y Y').trace.re| ≤ 2 := by
  let S := chsh X X' Y Y'
  have hermCHSH (M M' : Matrix A A ℂ) (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
      (chsh M M' Y Y').IsHermitian := by
    change (chsh M M' Y Y')ᴴ = _
    simp only [chsh, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_kronecker, hM.eq, hM'.eq, hY.eq, hY'.eq]
  have hS := hermCHSH X X' hX hX'
  have hSt : (partialTransposeRef S).IsHermitian := hermCHSH Xᵀ (X'ᵀ) hX.transpose hX'.transpose
  have htracePT : (partialTransposeRef ρ).trace = 1 := ht
  have ht1 := density_variance ρ S hρ ht hS
  have ht2 := density_variance (partialTransposeRef ρ) (partialTransposeRef S) hρPT htracePT hSt
  rw [trace_mul_partialTranspose ρ S] at ht2
  have hflip Q : (partialTransposeRef ρ * Q).trace = (ρ * partialTransposeRef Q).trace := by
    exact trace_mul_partialTranspose ρ (partialTransposeRef Q)
  rw [hflip] at ht2
  have hsquare : S * S + partialTransposeRef (partialTransposeRef S * partialTransposeRef S) =
      (8 : ℂ) • 1 := chsh_square_add_pt_square X X' Y Y' hx hx' hy hy'
  have htotal : (ρ * (S * S)).trace.re +
      (ρ * partialTransposeRef (partialTransposeRef S * partialTransposeRef S)).trace.re = 8 := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, hsquare,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, ht]
    norm_num
  have hh : (ρ * S).trace.re ^ 2 ≤ 4 := by linarith
  change |(ρ * S).trace.re| ≤ 2
  refine (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp ?_
  simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh

end QatlibQuantumEntanglement.Papers.PptBell99
