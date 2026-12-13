module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Fourier mixing of the Bob Gram operators

ArXiv:1807.03332v3, §3, Eqs. (14) and (16).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MaxEntMub18

open Matrix

/-- The coefficient mixing in Eq. (14), with the phase and Fourier
normalization included in the supplied matrix. -/
def mixed {J K I : Type*} [Fintype K] (F : Matrix J K ℂ)
    (B : K → Matrix I I ℂ) (j : J) : Matrix I I ℂ :=
  ∑ k, F j k • B k

private theorem gram_expansion {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
    (F : Matrix J K ℂ) (B : K → Matrix I I ℂ) :
    (∑ j, (mixed F B j)ᴴ * mixed F B j) =
      ∑ k, ∑ l, (∑ j, star (F j k) * F j l) • ((B k)ᴴ * B l) := by
  calc
    _ = ∑ j, ∑ k, ∑ l, (star (F j k) * F j l) • ((B k)ᴴ * B l) := by
      simp only [mixed, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_sum]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (F j _)]
    _ = ∑ k, ∑ j, ∑ l, (star (F j k) * F j l) • ((B k)ᴴ * B l) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]

/-- Orthogonal columns with norm one preserve the sum of Bob's
Gram operators, including operator-valued inputs. -/
theorem gram_sum {J K I : Type*} [Fintype J] [Fintype K] [Fintype I] [DecidableEq K]
    (F : Matrix J K ℂ) (B : K → Matrix I I ℂ) (hF : Fᴴ * F = 1) :
    (∑ j, (mixed F B j)ᴴ * mixed F B j) = ∑ k, (B k)ᴴ * B k := by
  rw [gram_expansion]
  have h (k l : K) : (∑ j, star (F j k) * F j l) = if k = l then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix K K ℂ => M k l) hF
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [h, ite_eq_left rfl, one_smul]
  · intro l _ hkl
    rw [h, ite_eq_right hkl.symm, zero_smul]
  · simp

/-- The actual Fourier coefficient matrix in Eq. (14) for a positive
number of settings, with the source phase for the selected mode. -/
noncomputable def fourier (n : ℕ) [NeZero n] (phase : ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun j k => (phase / (Real.sqrt n : ℂ)) * ZMod.stdAddChar (j*k)

private theorem star_char {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hz : ZMod.stdAddChar a ≠ 0 := by simp [ZMod.stdAddChar_apply]
  apply mul_right_cancel₀ hz
  calc
    star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
      change (starRingEnd ℂ) (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply,
        Circle.norm_coe]
      norm_num
    _ = ZMod.stdAddChar (-a) * ZMod.stdAddChar a := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private theorem phase_scale (n : ℕ) (phase : ℂ) (hphase : star phase * phase = 1) :
    star (phase / (Real.sqrt n : ℂ)) * (phase / (Real.sqrt n : ℂ)) = (n : ℂ)⁻¹ := by
  let s := Real.sqrt (n : ℝ)
  change star (phase / (s : ℂ)) * (phase / (s : ℂ)) = _
  have hs : (s : ℂ)^2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  change (starRingEnd ℂ) (phase / (s : ℂ)) * (phase / (s : ℂ)) = _
  change (starRingEnd ℂ) phase * phase = 1 at hphase
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, hphase, ← pow_two, hs, one_div]

private theorem fourier_isometry (n : ℕ) [NeZero n] (phase : ℂ) (hphase : star phase * phase = 1) :
    (fourier n phase)ᴴ * fourier n phase = 1 := by
  let r := phase / (Real.sqrt n : ℂ)
  have hnonzero : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  ext k l
  calc
    _ = ∑ j : ZMod n, (star r * r) * ZMod.stdAddChar (j*(l-k)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro j _
      change star (r * ZMod.stdAddChar (j*k)) * (r * ZMod.stdAddChar (j*l)) = _
      rw [star_mul, star_char]
      calc
        _ = (star r*r) * (ZMod.stdAddChar (-(j*k)) * ZMod.stdAddChar (j*l)) := by ring
        _ = _ := by
          rw [← AddChar.map_add_eq_mul]
          rw [show -(j*k) + j*l = j*(l-k) by ring]
    _ = _ := by
      change (∑ j : ZMod n, (star (phase / (Real.sqrt n : ℂ)) *
        (phase / (Real.sqrt n : ℂ))) * ZMod.stdAddChar (j*(l-k))) = _
      rw [← Finset.mul_sum, phase_scale n phase hphase,
        AddChar.sum_mulShift (l-k) (ZMod.isPrimitive_stdAddChar n), ZMod.card,
        Matrix.one_apply]
      by_cases h : k=l
      · subst l
        rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ hnonzero]
      · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h, Nat.cast_zero, mul_zero]

/-- The actual Fourier coefficients preserve the sum of Gram operators.
The phase can be any unit-modulus value allowed in Eq. (14). -/
theorem fourier_gram_sum {I : Type*} [Fintype I] (n : ℕ) [NeZero n] (phase : ℂ)
    (hphase : star phase * phase = 1) (B : ZMod n → Matrix I I ℂ) :
    (∑ j, (mixed (fourier n phase) B j)ᴴ * mixed (fourier n phase) B j) =
      ∑ k, (B k)ᴴ * B k :=
  gram_sum (fourier n phase) B (fourier_isometry n phase hphase)

end QatlibQuantumEntanglement.Papers.MaxEntMub18
