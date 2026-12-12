module

public import QatlibQuantumEntanglement.Papers.MubMaps17.MubMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rescaling the mutually unbiased measurement Gram data

Li, Lai, Fei and Wang, arXiv:1912.01807v1, Eqs. (2)–(4), Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MumWitness19

open Matrix
open QatlibQuantumEntanglement.Papers.MubMaps17
open scoped ComplexOrder

variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable [Fintype J] [DecidableEq J]

/-- Rescale a trace-one effect about the completely mixed operator. -/
noncomputable def recenter (R : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  (t : ℂ) • R + (↑((1 - t) / (Fintype.card I : ℝ)) : ℂ) • 1

/-- Affine rescaling multiplies the centered Gram entry by the square
of the rescaling factor. -/
theorem recenter_gram (P Q : Matrix I I ℂ) (t : ℝ) (hd : 0 < Fintype.card I)
    (hP : P.trace = 1) (hQ : Q.trace = 1) :
    (recenter P t * recenter Q t).trace.re =
      t ^ 2 * (P * Q).trace.re + (1 - t ^ 2) / (Fintype.card I : ℝ) := by
  let d : ℝ := Fintype.card I
  have hd₀ : 0 < d := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast hd
  unfold recenter
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, hP, hQ, smul_eq_mul, mul_one, Complex.add_re,
    Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  change t * (t * (P * Q).trace.re) + ((1 - t) / d) * t +
    (t * ((1 - t) / d) + ((1 - t) / d) * (((1 - t) / d) * d)) = _
  change _ = t ^ 2 * (P * Q).trace.re + (1 - t ^ 2) / d
  field_simp [hd₀.ne']
  ring

omit [DecidableEq J] in
/-- The rescaled effects keep trace one and form a complete family when
the number of outcomes is the system dimension. -/
theorem recenter_trace_complete (P : J → Matrix I I ℂ) (t : ℝ)
    (hd : 0 < Fintype.card I) (hcard : Fintype.card J = Fintype.card I)
    (hP : ∀ j, (P j).trace = 1) (hcomplete : ∑ j, P j = 1) :
    (∀ j, (recenter (P j) t).trace = 1) ∧ ∑ j, recenter (P j) t = 1 := by
  let d : ℝ := Fintype.card I
  have hd₀ : 0 < d := by
    change (0 : ℝ) < (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hscale : (1 - t) / d * d = 1 - t := div_mul_cancel₀ _ hd₀.ne'
  constructor
  · intro j
    rw [recenter, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, hP,
      smul_eq_mul, smul_eq_mul, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    change (t : ℂ) + (↑((1 - t) / d * d) : ℂ) = 1
    rw [hscale, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]
  · simp only [recenter, Finset.sum_add_distrib, ← Finset.smul_sum, hcomplete, Finset.sum_const,
      Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    change (t : ℂ) • (1 : Matrix I I ℂ) + (↑((1 - t) / d * d) : ℂ) • 1 = _
    rw [hscale, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

omit [Fintype A] [Fintype J] in
/-- The MUM Gram conditions become the MUB Gram conditions after scaling
the centered effects by the reciprocal efficiency factor. -/
theorem recenter_mum_gram (P : A → J → Matrix I I ℂ) (κ t : ℝ)
    (hd : 2 ≤ Fintype.card I)
    (hk : 0 < (Fintype.card I : ℝ) * κ - 1)
    (ht : t ^ 2 = ((Fintype.card I : ℝ) - 1) / ((Fintype.card I : ℝ) * κ - 1))
    (hP : ∀ a j, (P a j).trace = 1)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then κ else (1 - κ) / ((Fintype.card I : ℝ) - 1)
      else 1 / (Fintype.card I : ℝ)) :
    ∀ a i b j, (recenter (P a i) t * recenter (P b j) t).trace.re =
      if a = b then if i = j then 1 else 0 else 1 / (Fintype.card I : ℝ) := by
  let d : ℝ := Fintype.card I
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd₀ : d ≠ 0 := by linarith
  have hd₁ : d - 1 ≠ 0 := by linarith
  have hκ : d * κ - 1 ≠ 0 := ne_of_gt hk
  intro a i b j
  rw [recenter_gram _ _ t (by omega) (hP a i) (hP b j), hGram, ht]
  change (d - 1) / (d * κ - 1) *
    (if a = b then if i = j then κ else (1 - κ) / (d - 1) else 1 / d) +
    (1 - (d - 1) / (d * κ - 1)) / d = _
  change _ = if a = b then if i = j then 1 else 0 else 1 / d
  by_cases hab : a = b
  · by_cases hij : i = j <;> simp [hab, hij] <;> field_simp [hd₀, hd₁, hκ] <;> ring
  · simp [hab]
    ring

/-- The Eq. (7) MUM map on the trace-one input whose centered part is X. -/
noncomputable def mumImage (P : A → J → Matrix I I ℂ) (O : A → Matrix J J ℝ)
    (κ : ℝ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  (↑((Fintype.card I : ℝ)⁻¹) : ℂ) • 1 -
    (↑(((Fintype.card I : ℝ) * κ - 1)⁻¹) : ℂ) •
      combineProjectors P (fun a => O a *ᵥ fun j => (X * P a j).trace.re)


/-- The trace-one MUM map is positive under the efficiency and
centered purity hypotheses of Theorem 1. -/
theorem mumImage_posSemidef
    (P : A → J → Matrix I I ℂ) (O : A → Matrix J J ℝ) (κ : ℝ) (X : Matrix I I ℂ)
    (hd : 2 ≤ Fintype.card I) (hκ : 0 < (Fintype.card I : ℝ) * κ - 1)
    (hX : X.IsHermitian) (htr : X.trace = 0)
    (hPurity : (X * X).trace.re ≤ ((Fintype.card I : ℝ) - 1) / (Fintype.card I : ℝ))
    (hPh : ∀ a j, (P a j).IsHermitian) (hPTrace : ∀ a j, (P a j).trace = 1)
    (hCard : Fintype.card J = Fintype.card I) (hComplete : ∀ a, ∑ j, P a j = 1)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then κ else (1 - κ) / ((Fintype.card I : ℝ) - 1)
      else 1 / (Fintype.card I : ℝ))
    (hO : ∀ a, (O a)ᵀ * O a = 1) (hcols : ∀ a j, ∑ i, O a i j = 1) :
    (mumImage P O κ X).PosSemidef ∧ (mumImage P O κ X).trace = 1 := by
  let d : ℝ := Fintype.card I
  let t := Real.sqrt ((d - 1) / (d * κ - 1))
  let w := (1 - t) / d
  let P' (a : A) (j : J) := recenter (P a j) t
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have ht : t ^ 2 = (d - 1) / (d * κ - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) hκ.le)
  have hP'h a j : (P' a j).IsHermitian := by
    have hone : (1 : Matrix I I ℂ).IsHermitian := Matrix.isHermitian_one
    exact (IsSelfAdjoint.smul (Complex.conj_ofReal _) (hPh a j)).add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) hone)
  have hP'Trace a : ∀ j, (P' a j).trace = 1 :=
    (recenter_trace_complete (P a) t (by omega) hCard (hPTrace a) (hComplete a)).1
  have hP'Complete a : ∑ j, P' a j = 1 :=
    (recenter_trace_complete (P a) t (by omega) hCard (hPTrace a) (hComplete a)).2
  have hP'Gram := recenter_mum_gram P κ t hd hκ ht hPTrace hGram
  have hgood := mubImage_posSemidef P' O X hd hX htr hPurity hP'h hP'Trace hP'Complete hP'Gram
    hO (fun _ => 1) hcols
  let x (a : A) (j : J) := (X * P a j).trace.re
  let y (a : A) := O a *ᵥ x a
  have hxzero a : ∑ j, x a j = 0 := by
    dsimp only [x]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hComplete a, Matrix.mul_one, htr,
      Complex.zero_re]
  have hyzero a : ∑ j, y a j = 0 :=
    coefficientMix_sum_zero (O a) (x a) 1 (hxzero a) (hcols a)
  have hentry a j : (X * P' a j).trace.re = t * x a j := by
    change (X * ((t : ℂ) • P a j + (w : ℂ) • 1)).trace.re = _
    simp [x, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, htr]
  have hmix a : (O a *ᵥ fun j => (X * P' a j).trace.re) = t • y a := by
    simp_rw [hentry]
    exact Matrix.mulVec_smul (O a) t (x a)
  have hcombine : combineProjectors P' (fun a => O a *ᵥ fun j => (X * P' a j).trace.re) =
      (↑(t ^ 2) : ℂ) • combineProjectors P y := by
    unfold combineProjectors
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hmix, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (↑(t ^ 2) : ℂ) • (∑ j, (y a j : ℂ) • P a j) +
          (↑(t * w) : ℂ) • (∑ j, (y a j : ℂ) • (1 : Matrix I I ℂ)) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change (↑(t * y a j) : ℂ) • ((t : ℂ) • P a j + (w : ℂ) • 1) = _
        simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      _ = _ := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, hyzero, Complex.ofReal_zero, zero_smul,
          smul_zero, add_zero]
  have hcoeff : (d - 1)⁻¹ * t ^ 2 = (d * κ - 1)⁻¹ := by
    rw [ht]
    have hd₁ : d - 1 ≠ 0 := by linarith
    field_simp [hd₁, hκ.ne']
  have hsame : mubImage P' O X = mumImage P O κ X := by
    rw [mubImage, mumImage, hcombine, smul_smul, ← Complex.ofReal_mul]
    change (↑d⁻¹ : ℂ) • 1 - (↑((d - 1)⁻¹ * t ^ 2) : ℂ) • combineProjectors P y = _
    rw [hcoeff]
  rwa [hsame] at hgood

end QatlibQuantumEntanglement.Papers.MumWitness19
