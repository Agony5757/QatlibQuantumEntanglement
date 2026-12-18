module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli weights and finite noise-guessing error accounting

ArXiv:2310.19914v4, Eqs. (11)–(16). The code, syndrome and numerical
simulation claims retain their original scope in the source review.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NoiseGuess23

/-- Eq. (12): probability of one specified weight-w Pauli error string. -/
noncomputable def errorProbability (n w : ℕ) (p : ℝ) : ℝ := (p / 3) ^ w * (1 - p) ^ (n - w)

/-- A common no-error factor exposes the weight-dependent geometric ratio. -/
theorem errorProbability_factor {n w : ℕ} {p : ℝ} (hw : w ≤ n) (hp : p < 1) :
    errorProbability n w p = (1 - p) ^ n * (p / (3 * (1 - p))) ^ w := by
  have hp1 : 1 - p ≠ 0 := by linarith
  have hfactor : (1 - p) ^ n = (1 - p) ^ (n - w) * (1 - p) ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  unfold errorProbability
  rw [hfactor, div_pow, div_pow]
  field_simp [hp1]
  rw [mul_pow]
  ring

/-- For p<3/4, specified error strings have nonincreasing probability with weight. -/
theorem errorProbability_antitone {n w v : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 3 / 4) (hwv : w ≤ v) (hvn : v ≤ n) :
    errorProbability n v p ≤ errorProbability n w p := by
  have hp1 : p < 1 := by linarith
  have hden : 0 < 3 * (1 - p) := by positivity
  have hq0 : 0 ≤ p / (3 * (1 - p)) := div_nonneg hp0 hden.le
  have hq1 : p / (3 * (1 - p)) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [errorProbability_factor (hwv.trans hvn) hp1, errorProbability_factor hvn hp1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hwv)
    (pow_nonneg (by linarith) n)

/-- Eq. (11): number of weight-w Pauli strings. -/
def pauliWeightCount (n w : ℕ) : ℕ := Nat.choose n w * 3 ^ w

theorem pauliWeightCount_zero (n : ℕ) : pauliWeightCount n 0 = 1 := by
  simp [pauliWeightCount]

/-- The binomial mass for an integer number of errors. -/
def binomialMass (n i : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- Eq. (15): probability of not correctly identifying the error after truncation. -/
def decodingError (fraction binomial : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range (t + 1), fraction i * binomial i

/-- At t=0, correction of only the zero-weight configuration gives the printed no-syndrome limit. -/
theorem decodingError_zero {n : ℕ} {p : ℝ} :
    decodingError (fun _ => 1) (fun i => binomialMass n i p) 0 = 1 - (1 - p) ^ n := by
  simp [decodingError, binomialMass]

/-- A proved average-fidelity lower bound gives purification when it exceeds the input fidelity. -/
theorem purification_of_average_bound {average lower input : ℝ}
    (hb : lower ≤ average) (hp : input < lower) : input < average := by
  linarith

/-- The printed per-pair auxiliary-qubit overhead 3(n/k−1). -/
noncomputable def auxiliaryOverhead (n k : ℝ) : ℝ := 3 * (n / k - 1)

theorem auxiliaryOverhead_nonneg {n k : ℝ} (hk : 0 < k) (hkn : k ≤ n) :
    0 ≤ auxiliaryOverhead n k := by
  have hfrac : 1 ≤ n / k := (one_le_div hk).mpr hkn
  unfold auxiliaryOverhead
  positivity

end QatlibQuantumEntanglement.Papers.NoiseGuess23
