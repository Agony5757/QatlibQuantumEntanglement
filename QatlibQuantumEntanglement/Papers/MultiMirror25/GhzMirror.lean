module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The canonical GHZ witness and its normalized mirror

Seong, Bera, Hiesmayr, Chruscinski and Bae, arXiv:2510.06863v2,
Eq. (57) and the canonical GHZ example.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiMirror25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- Computational labels for n qubits. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- The GHZ amplitude before division by the square root of two. -/
def ghzAmplitude {n : ℕ} (p : Bits n) : ℂ :=
  if p = (fun _ => 0) ∨ p = (fun _ => 1) then 1 else 0

/-- The normalized GHZ projector for nonempty registers. -/
noncomputable def ghzProjector (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  (1 / 2 : ℂ) • pureState ghzAmplitude

/-- The normalization factor in Eq. (57). -/
noncomputable def ghzScale (n : ℕ) : ℝ := ((2 : ℝ) ^ n / 2 - 1)⁻¹

/-- The canonical trace-one GHZ witness in Eq. (57). -/
noncomputable def canonicalGhzWitness (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  (ghzScale n : ℂ) • ((1 / 2 : ℂ) • 1 - ghzProjector n)

/-- The two endpoint configurations give a trace-one positive projector. -/
theorem ghzProjector_density (n : ℕ) [NeZero n] :
    (ghzProjector n).PosSemidef ∧ (ghzProjector n).trace = 1 := by
  classical
  have hneq : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro heq
    have hh := congrFun heq (0 : Fin n)
    norm_num at hh
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star ghzAmplitude).smul (by norm_num [Complex.le_def]), ?_⟩
  rw [ghzProjector, Matrix.trace_smul, pureState, Matrix.trace_vecMulVec]
  have hh (p : Bits n) : ghzAmplitude p * star (ghzAmplitude p) =
      (if p = (fun _ => 0) then 1 else 0) + (if p = (fun _ => 1) then 1 else 0) := by
    by_cases h₀ : p = (fun _ => 0)
    · subst p
      simp [ghzAmplitude, hneq]
    · by_cases h₁ : p = (fun _ => 1)
      · subst p
        simp [ghzAmplitude, h₀]
      · simp [ghzAmplitude, h₀, h₁]
  simp only [dotProduct, Pi.star_apply, hh, Finset.sum_add_distrib, Fintype.sum_ite_eq', smul_eq_mul]
  norm_num

/-- The canonical witness has unit trace. -/
theorem canonicalGhzWitness_trace {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (canonicalGhzWitness n).trace = 1 := by
  have hn' : 2 ≤ (2 : ℝ) ^ n / 2 := by
    have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at hpow ⊢
    linarith
  have hne : (2 : ℝ) ^ n / 2 - 1 ≠ 0 := by linarith
  rw [canonicalGhzWitness, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, (ghzProjector_density n).2, smul_eq_mul, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  change (↑(ghzScale n) : ℂ) * ((1 / 2 : ℂ) * 2 ^ n - 1) = 1
  have he : ((1 / 2 : ℂ) * 2 ^ n - 1) = (↑((2 : ℝ) ^ n / 2 - 1) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_mul, ghzScale, inv_mul_cancel₀ hne, Complex.ofReal_one]

/-- The upper witness threshold gives the unnormalized mirror as
a positive multiple of the GHZ projector. -/
theorem ghzMirror_eq {n : ℕ} :
    (↑(ghzScale n / 2) : ℂ) • 1 - canonicalGhzWitness n = (ghzScale n : ℂ) • ghzProjector n := by
  unfold canonicalGhzWitness
  rw [smul_sub, smul_smul]
  have he : (ghzScale n : ℂ) * (1 / 2) = (↑(ghzScale n / 2) : ℂ) := by
    push_cast
    ring
  rw [he]
  abel

/-- The exact mirrored score is bounded above by the original
threshold on all positive trace-one states. -/
theorem canonicalGhzWitness_upper {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (canonicalGhzWitness n * ρ).trace.re ≤ ghzScale n / 2 := by
  have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hscale : 0 ≤ ghzScale n := by
    unfold ghzScale
    apply inv_nonneg.mpr
    norm_num at hpow
    linarith
  have hm := (ghzProjector_density n).1.smul (Complex.zero_le_real.mpr hscale)
  rw [← ghzMirror_eq] at hm
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hm hρ)).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    htr, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h
  linarith


/-- A product computational state with one excited bit attains the
canonical upper threshold. -/
theorem canonicalGhzWitness_attains_upper {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Bits n, (canonicalGhzWitness n * Matrix.single s s 1).trace.re = ghzScale n / 2 := by
  let s : Bits n := fun i => if i.val = 0 then 1 else 0
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hzero : s ≠ (fun _ => 0) := by
    intro h
    have hh := congrFun h i₀
    norm_num [s, i₀] at hh
  have hone : s ≠ (fun _ => 1) := by
    intro h
    have hh := congrFun h i₁
    norm_num [s, i₁] at hh
  refine ⟨s, ?_⟩
  simp [Matrix.trace_mul_single, canonicalGhzWitness, ghzProjector, pureState,
    Matrix.vecMulVec_apply, ghzAmplitude, hzero, hone, Complex.mul_re]
  ring

/-- Dividing the unnormalized mirror by its trace yields the
canonical GHZ projector in the normalized convention. -/
theorem ghzMirror_normalized {n : ℕ} (hn : 2 ≤ n) :
    (↑((ghzScale n)⁻¹) : ℂ) •
      ((↑(ghzScale n / 2) : ℂ) • 1 - canonicalGhzWitness n) = ghzProjector n := by
  have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hs : ghzScale n ≠ 0 := by
    unfold ghzScale
    apply inv_ne_zero
    norm_num at hpow
    linarith
  rw [ghzMirror_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_smul]

end QatlibQuantumEntanglement.Papers.MultiMirror25
