module

public import QatlibQuantumEntanglement.Papers.RandWit24.DiscreteTwirling
public import Mathlib.Analysis.Matrix.Order

/-!
# Infidelity of the tuned local measurement

The diagonal effects of the discrete twirl preserve measurement
infidelity and satisfy the Loewner bounds of Eq. (17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RandWit24

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One computational-basis outcome of the target projective measurement. -/
def targetProjector (i : ι) : Matrix ι ι ℂ := diagonal fun j => if j = i then 1 else 0

/-- The infidelity of Eq. (1) in the target measurement basis. -/
noncomputable def measurementInfidelity (M : ι → Matrix ι ι ℂ) : ℝ :=
  1 - (∑ i, (M i i i).re) / (Fintype.card ι : ℝ)

/-- The diagonal pinching preserves the target measurement infidelity. -/
theorem measurementInfidelity_signTwirled (M : ι → Matrix ι ι ℂ) :
    measurementInfidelity (fun i => signTwirled (M i)) = measurementInfidelity M := by
  simp [measurementInfidelity, signTwirled_eq_diagonal]

/-- The entrywise tuned-measurement error bounds of Eq. (17). -/
theorem tuned_effect_basis_bounds [Nonempty ι] (M : ι → Matrix ι ι ℂ)
    (hM : ∀ i, (M i).PosSemidef) (hcomplete : ∑ i, M i = 1)
    (ε : ℝ) (hε : measurementInfidelity M ≤ ε) :
    ∀ i, 1 - (Fintype.card ι : ℝ) * ε ≤ (M i i i).re ∧ (M i i i).re ≤ 1 ∧
      ∀ j, j ≠ i → (M i j j).re ≤ (Fintype.card ι : ℝ) * ε := by
  have hnonneg (i j : ι) : 0 ≤ (M i j j).re :=
    (Complex.nonneg_iff.mp ((hM i).diag_nonneg (i := j))).1
  have hsum (j : ι) : ∑ i, (M i j j).re = 1 := by
    have he := congrArg (fun A : Matrix ι ι ℂ => (A j j).re) hcomplete
    simpa [Matrix.sum_apply, Complex.re_sum] using he
  have hle (i j : ι) : (M i j j).re ≤ 1 := by
    rw [← hsum j]
    exact Finset.single_le_sum (fun k _ => hnonneg k j) (Finset.mem_univ i)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdeficit : ∑ j, (1 - (M j j j).re) ≤ (Fintype.card ι : ℝ) * ε := by
    have h := (le_div_iff₀ hcard).mp (sub_le_comm.mp hε)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hdiag (j : ι) : 1 - (Fintype.card ι : ℝ) * ε ≤ (M j j j).re := by
    have h : 1 - (M j j j).re ≤ (Fintype.card ι : ℝ) * ε :=
      (Finset.single_le_sum (f := fun k => 1 - (M k k k).re)
        (fun k _ => sub_nonneg.mpr (hle k k)) (Finset.mem_univ j)).trans hdeficit
    linarith
  refine fun i => ⟨hdiag i, hle i i, ?_⟩
  intro j hij
  have hsingle : (M i j j).re ≤ ∑ k ∈ Finset.univ.erase j, (M k j j).re :=
    Finset.single_le_sum (f := fun k => (M k j j).re)
      (fun k _ => hnonneg k j) (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ i⟩)
  have herase := Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun k => (M k j j).re) (Finset.mem_univ j)
  rw [hsum j] at herase
  linarith [hdiag j]

/-- The two Loewner-order bounds of Eq. (17) for the tuned outcome. -/
theorem signTwirled_effect_bounds [Nonempty ι] (M : ι → Matrix ι ι ℂ)
    (hM : ∀ i, (M i).PosSemidef) (hcomplete : ∑ i, M i = 1)
    (ε : ℝ) (hε : measurementInfidelity M ≤ ε) (i : ι) :
    let δ := (Fintype.card ι : ℝ) * ε
    ((1 - δ : ℝ) : ℂ) • targetProjector i ≤ signTwirled (M i) ∧
      signTwirled (M i) ≤ ((1 - δ : ℝ) : ℂ) • targetProjector i +
        (δ : ℂ) • (1 : Matrix ι ι ℂ) := by
  let δ := (Fintype.card ι : ℝ) * ε
  change ((1 - δ : ℝ) : ℂ) • targetProjector i ≤ signTwirled (M i) ∧ _
  obtain ⟨hdiag, hupper, hoff⟩ := tuned_effect_basis_bounds M hM hcomplete ε hε i
  have hc (j : ι) := Complex.nonneg_iff.mp ((hM i).diag_nonneg (i := j))
  have ht : signTwirled (M i) = diagonal (fun j => ((M i j j).re : ℂ)) := by
    rw [signTwirled_eq_diagonal]
    congr 1
    funext j
    apply Complex.ext
    · rfl
    · simpa using (hc j).2.symm
  constructor
  · rw [Matrix.le_iff, ht, targetProjector, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro j
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, mul_one, ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr hdiag
    · rw [ite_eq_right hj, mul_zero, sub_zero, Complex.zero_le_real]
      exact (hc j).1
  · rw [Matrix.le_iff, ht, targetProjector, ← diagonal_one, ← diagonal_smul, ← diagonal_smul,
      diagonal_add, diagonal_sub, posSemidef_diagonal_iff]
    intro j
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, mul_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.zero_le_real]
      linarith
    · rw [ite_eq_right hj, mul_zero, zero_add, ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr (hoff j hj)

end QatlibQuantumEntanglement.Papers.RandWit24
