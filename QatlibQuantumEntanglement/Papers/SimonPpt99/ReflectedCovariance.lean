module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Reflection of the two-mode uncertainty matrix

Simon, arXiv:quant-ph/9909044v1, Eqs. (5), (7), (9)–(10).
The finite coordinates are ordered by quadrature first and then mode.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SimonPpt99

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped Kronecker ComplexOrder

/-- The two quadrature and two mode labels. -/
abbrev PhaseIndex := Fin 2 × Fin 2

/-- The canonical symplectic form on a single mode. -/
def canonicalJ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- The symplectic form of two independent modes. -/
def omega : Matrix PhaseIndex PhaseIndex ℂ :=
  canonicalJ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The reflection reversing the momentum of the second mode. -/
def reflection : Matrix PhaseIndex PhaseIndex ℂ :=
  diagonal (fun p : PhaseIndex => if p = (1, 1) then (-1 : ℂ) else 1)

private theorem reflection_adjoint : reflectionᴴ = reflection := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [reflection, Matrix.diagonal]

private theorem reflection_sq : reflection * reflection = 1 := by
  rw [reflection, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num

/-- The Hermitian uncertainty matrix for a supplied covariance. -/
noncomputable def uncertainty (V : Matrix PhaseIndex PhaseIndex ℂ) : Matrix PhaseIndex PhaseIndex ℂ :=
  V + (Complex.I / 2) • omega

/-- Equations (9) and (10) are equivalent by congruence with the reflection. -/
theorem reflected_uncertainty_iff (V : Matrix PhaseIndex PhaseIndex ℂ) :
    (uncertainty (reflection * V * reflection)).PosSemidef ↔
      (V + (Complex.I / 2) • (reflection * omega * reflection)).PosSemidef := by
  have hunit : IsUnit reflection := ⟨⟨reflection, reflection, reflection_sq, reflection_sq⟩, rfl⟩
  have h : uncertainty (reflection * V * reflection) =
      reflection * (V + (Complex.I / 2) • (reflection * omega * reflection)) * reflectionᴴ := by
    rw [uncertainty, reflection_adjoint, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have he : reflection * (reflection * omega * reflection) * reflection = omega := by
      calc
        _ = (reflection * reflection) * omega * (reflection * reflection) := by noncomm_ring
        _ = _ := by rw [reflection_sq, Matrix.one_mul, Matrix.mul_one]
    rw [he]
  rw [h]
  exact hunit.posSemidef_star_right_conjugate_iff

/-- Exchange the two mode coordinates. -/
def modeSwap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Relative sign of the two quadrature correlations. -/
def modeSign : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Equal local covariances with opposite position and momentum correlations. -/
def squeezedCovariance (a c : ℝ) : Matrix PhaseIndex PhaseIndex ℂ :=
  (a : ℂ) • 1 + (c : ℂ) • (modeSign ⊗ₖ modeSwap)

private theorem reflection_squeezedCovariance (a c : ℝ) :
    reflection * squeezedCovariance a c * reflection =
      (a : ℂ) • 1 + (c : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ modeSwap) := by
  unfold reflection
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [squeezedCovariance, Matrix.one_apply, modeSign, modeSwap, Matrix.kroneckerMap_apply]

private def modeMix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

private def mixer : Matrix PhaseIndex PhaseIndex ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ modeMix

private theorem modeMix_adjoint : modeMixᴴ = modeMix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [modeMix]

private theorem modeMix_sq : modeMix * modeMix = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modeMix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem modeMix_swap : modeMix * modeSwap * modeMix = (2 : ℂ) • modeSign := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modeMix, modeSwap, modeSign, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mixer_action (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    mixer * (A ⊗ₖ B) * mixerᴴ = A ⊗ₖ (modeMix * B * modeMix) := by
  simp only [mixer, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, modeMix_adjoint,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem mixer_unit : IsUnit mixer := by
  have hh : mixer * mixer = (2 : ℂ) • 1 := by
    rw [mixer, ← Matrix.mul_kronecker_mul, Matrix.one_mul, modeMix_sq,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hinv : mixer * (1 / 2 : ℂ) • mixer = 1 := by
    rw [Matrix.mul_smul, hh, smul_smul]
    norm_num
  have hinv' : ((1 / 2 : ℂ) • mixer) * mixer = 1 := by
    rw [Matrix.smul_mul, hh, smul_smul]
    norm_num
  exact ⟨⟨mixer, (1 / 2 : ℂ) • mixer, hinv, hinv'⟩, rfl⟩

private theorem mixer_squeezedUncertainty (a c : ℝ) :
    mixer * uncertainty (reflection * squeezedCovariance a c * reflection) * mixerᴴ =
      (2 : ℂ) • Matrix.blockDiagonal (fun j : Fin 2 =>
        pairBlock (a + if j = 0 then c else -c) (a + if j = 0 then c else -c) (Complex.I / 2)) := by
  rw [reflection_squeezedCovariance, uncertainty, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.one_kronecker_one, omega, mixer_action,
    Matrix.mul_one, modeMix_sq, modeMix_swap, Matrix.kronecker_smul]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.blockDiagonal, Matrix.kroneckerMap_apply, Matrix.one_apply, canonicalJ,
      modeSign, pairBlock, Complex.ofReal_add] <;> ring

private theorem double_posSemidef_iff (X : Matrix PhaseIndex PhaseIndex ℂ) :
    ((2 : ℂ) • X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h
    have hh := h.smul (a := (1 / 2 : ℂ)) (by norm_num [Complex.le_def])
    rw [smul_smul] at hh
    norm_num at hh
    exact hh
  · exact fun h => h.smul (by norm_num [Complex.le_def])

private theorem uncertainty_pair_iff (a : ℝ) :
    (pairBlock a a (Complex.I / 2)).PosSemidef ↔ 1 / 2 ≤ a := by
  rw [pairBlock_posSemidef_iff]
  have hz : Complex.normSq (Complex.I / 2) = 1 / 4 := by
    rw [map_div₀, Complex.normSq_I]
    norm_num [Complex.normSq_apply]
  rw [hz]
  constructor
  · rintro ⟨ha, _, hs⟩
    by_contra! h
    have hn : 0 < (1 / 2 - a) * (1 / 2 + a) := mul_pos (by linarith) (by linarith)
    nlinarith
  · intro h
    have ha : 0 ≤ a := by linarith
    exact ⟨ha, ha, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + 1 / 2 by linarith)]⟩

/-- In the symmetric squeezed covariance family the reflected uncertainty
matrix is positive exactly when the lower normal-mode variance is at least one half. -/
theorem squeezedCovariance_ppt_iff (a c : ℝ) :
    (uncertainty (reflection * squeezedCovariance a c * reflection)).PosSemidef ↔
      1 / 2 ≤ a - |c| := by
  have h := mixer_unit.posSemidef_star_right_conjugate_iff
    (x := uncertainty (reflection * squeezedCovariance a c * reflection))
  rw [Matrix.star_eq_conjTranspose, mixer_squeezedUncertainty, double_posSemidef_iff,
    blockDiagonal_posSemidef_iff] at h
  rw [← h]
  simp only [Fin.forall_fin_two, uncertainty_pair_iff, Fin.isValue]
  norm_num
  constructor
  · intro hs
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      linarith [hs.2]
    · rw [abs_of_neg (lt_of_not_ge hc)]
      linarith [hs.1]
  · intro hs
    exact ⟨by linarith [neg_le_abs c], by linarith [le_abs_self c]⟩

end QatlibQuantumEntanglement.Papers.SimonPpt99
