module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The generalized quasiprobability spectrum on a finite Fock cutoff

Yan, Hou, Qi and He, arXiv:2507.08252v2, Eq. (3.2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvNetwork25

/-- Relative eigenvalues before the overall normalization of (3.2). -/
noncomputable def eigenvalue (s : ℝ) (n : ℕ) : ℝ := ((s + 1) / (s - 1)) ^ n

/-- Nonpositive ordering has contractive eigenvalues at every occupation. -/
theorem eigenvalue_abs_le (s : ℝ) (hs : s ≤ 0) (n : ℕ) : |eigenvalue s n| ≤ 1 := by
  have hden : 0 < 1 - s := by linarith
  have hratio : |(s + 1) / (s - 1)| ≤ 1 := by
    rw [abs_div, abs_of_neg (show s - 1 < 0 by linarith)]
    apply (div_le_iff₀ (show 0 < -(s - 1) by linarith)).mpr
    rw [one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [eigenvalue, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hratio

/-- At Wigner ordering, the eigenvalues are exactly number parity. -/
theorem eigenvalue_wigner (n : ℕ) : eigenvalue 0 n = (-1 : ℝ) ^ n := by
  norm_num [eigenvalue]

/-- For anti-normal ordering only the vacuum coefficient remains. -/
theorem eigenvalue_antinormal (n : ℕ) :
    eigenvalue (-1) n = if n = 0 then 1 else 0 := by
  cases n <;> norm_num [eigenvalue]

/-- Every finite occupation distribution has the normalized correlation bound. -/
theorem finite_expectation_abs_le {n : ℕ} (s : ℝ) (hs : s ≤ 0) (p : Fin n → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hn : ∑ k, p k = 1) :
    |∑ k, p k * eigenvalue s k.val| ≤ 1 := by
  calc
    |∑ k, p k * eigenvalue s k.val| ≤ ∑ k, |p k * eigenvalue s k.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k := Finset.sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (hp k)]
      simpa using mul_le_mul_of_nonneg_left (eigenvalue_abs_le s hs k.val) (hp k)
    _ = 1 := hn

/-- At positive nonsingular ordering the absolute eigenvalues tend to infinity
as the Fock number grows. -/
theorem positive_ordering_diverges (s : ℝ) (hs : 0 < s) (hne : s ≠ 1) :
    Filter.Tendsto (fun n => |eigenvalue s n|) Filter.atTop Filter.atTop := by
  have hratio : 1 < |(s + 1) / (s - 1)| := by
    rw [abs_div, abs_of_pos (show 0 < s + 1 by linarith)]
    apply (lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
    rw [one_mul]
    rcases le_total 1 s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
  simpa only [eigenvalue, abs_pow] using tendsto_pow_atTop_atTop_of_one_lt hratio

end QatlibQuantumEntanglement.Papers.CvNetwork25
