module

public import QatlibQuantumEntanglement.Papers.MaxEntMub18.FourierGramSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mutually unbiased Fourier-basis overlaps

ArXiv:1309.2271v1, Eq. (1): every computational/Fourier overlap has squared modulus `1/d`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubBound13

/-- Computational-to-Fourier transition amplitude in dimension `n`. -/
noncomputable def mubAmplitude (n : ℕ) [NeZero n] (j k : ZMod n) : ℂ :=
  QatlibQuantumEntanglement.Papers.MaxEntMub18.fourier n 1 j k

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

private theorem fourier_scale (n : ℕ) [NeZero n] :
    star (1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ)) = (n : ℂ)⁻¹ := by
  let s := Real.sqrt (n : ℝ)
  change star (1 / (s : ℂ)) * (1 / (s : ℂ)) = _
  have hs : (s : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  change (starRingEnd ℂ) (1 / (s : ℂ)) * (1 / (s : ℂ)) = _
  rw [map_div₀, Complex.conj_ofReal, map_one, div_mul_div_comm, one_mul,
    show (s : ℂ) * (s : ℂ) = (s : ℂ) ^ 2 from (pow_two _).symm, hs, one_div]

/-- Eq. (1) in conjugate-product form: `|⟨j|F k⟩|² = 1/n`. -/
theorem mub_overlap (n : ℕ) [NeZero n] (j k : ZMod n) :
    star (mubAmplitude n j k) * mubAmplitude n j k = (n : ℂ)⁻¹ := by
  unfold mubAmplitude QatlibQuantumEntanglement.Papers.MaxEntMub18.fourier
  rw [star_mul, star_char]
  calc
    _ = (star (1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) *
        (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j * k)) := by ring
    _ = _ := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, fourier_scale, mul_one]

/-- Qubit instance of the MUB overlap identity. -/
theorem mub_overlap_two (j k : ZMod 2) :
    star (mubAmplitude 2 j k) * mubAmplitude 2 j k = (2 : ℂ)⁻¹ := mub_overlap 2 j k

/-- Qutrit instance of the MUB overlap identity. -/
theorem mub_overlap_three (j k : ZMod 3) :
    star (mubAmplitude 3 j k) * mubAmplitude 3 j k = (3 : ℂ)⁻¹ := mub_overlap 3 j k

end QatlibQuantumEntanglement.Papers.MubBound13
