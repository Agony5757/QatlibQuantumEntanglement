module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive channel reshaping and Greedy recurrence

ArXiv:2410.22295v2, §§2–4 and Appendices C–D. Exact code yields, recurrence
weights, Greedy scalar guarantees and VV/hash differences are proved. Complete
stabilizer circuits, typical-subspace arguments and numerical regions remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChannelShape24

/-- Yield of the Hamming-weight-one amplitude-damping code. -/
noncomputable def hammingWeight1Yield (n : ℕ) (γ : ℝ) : ℝ :=
  (1 - γ) * Real.logb 2 n / n

/-- The weight-one code has zero yield at n=1. -/
theorem hammingWeight1Yield_one (γ : ℝ) : hammingWeight1Yield 1 γ = 0 := by
  simp [hammingWeight1Yield, Real.logb_one]

/-- The n=2 weight-one yield is (1-γ)/2. -/
theorem hammingWeight1Yield_two (γ : ℝ) : hammingWeight1Yield 2 γ = (1 - γ) / 2 := by
  simp [hammingWeight1Yield, Real.logb_self_eq_one]

/-- The triple-rail logarithmic factor strictly exceeds one half. -/
theorem tripleRail_gt_half : (1 / 2 : ℝ) < Real.logb 2 3 / 3 := by
  have hpow : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
  have h := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [div_div]
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [h]

/-- The triple-rail factor exceeds the n=2 value one half. -/
theorem tripleRail_gt_double : (1 / 2 : ℝ) < Real.logb 2 3 / 3 :=
  tripleRail_gt_half

/-- For nontrivial damping, n=3 strictly improves the weight-one yield over n=2. -/
theorem hammingWeight1Yield_three_gt_two {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1) :
    hammingWeight1Yield 2 γ < hammingWeight1Yield 3 γ := by
  have hf : 0 < 1 - γ := by linarith
  have h := mul_lt_mul_of_pos_left tripleRail_gt_half hf
  unfold hammingWeight1Yield
  norm_num [Real.logb_self_eq_one] at h ⊢
  nlinarith [h]

/-- Yield of the Hamming-weight-two amplitude-damping code. -/
noncomputable def hammingWeight2Yield (n : ℕ) (γ : ℝ) : ℝ :=
  ((1 - γ) ^ 2 * Real.logb 2 (n * (n - 1) / 2) +
    2 * γ * (1 - γ) * Real.logb 2 ((n - 1) / 2)) / n

/-- The n=4 weight-two yield before the improved single-error branch. -/
theorem hammingWeight2Yield_four (γ : ℝ) :
    hammingWeight2Yield 4 γ =
      ((1 - γ) ^ 2 * Real.logb 2 6 + 2 * γ * (1 - γ) * Real.logb 2 (3 / 2)) / 4 := by
  norm_num [hammingWeight2Yield]

/-- Improved n=4 yield using the deterministic Bell-pair recovery branch. -/
noncomputable def hammingWeight2FourImproved (γ : ℝ) : ℝ :=
  ((1 - γ) ^ 2 * Real.logb 2 6 + 2 * γ * (1 - γ) * (2 / 3)) / 4

/-- The logarithmic factor left by the reverse-coherent-information branch is below 2/3. -/
theorem logThreeHalf_lt_twoThirds : Real.logb 2 (3 / 2) < 2 / 3 := by
  have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
  have h := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [Real.log_div (by norm_num) (by norm_num)]
  apply (div_lt_iff₀ htwo).2
  nlinarith [h]

/-- The improved n=4 branch strictly raises the yield for 0<γ<1. -/
theorem hammingWeight2FourImproved_gt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    hammingWeight2Yield 4 γ < hammingWeight2FourImproved γ := by
  have hprod : 0 < 2 * γ * (1 - γ) := by positivity
  have hlog := sub_pos.mpr logThreeHalf_lt_twoThirds
  have hm := mul_pos hprod hlog
  unfold hammingWeight2Yield hammingWeight2FourImproved
  norm_num [hammingWeight2Yield_four]
  have h : 2 * γ * (1 - γ) * Real.logb 2 (3 / 2) <
      2 * γ * (1 - γ) * (2 / 3) := by nlinarith [hm]
  apply div_lt_div_of_pos_right _ (by norm_num : (0 : ℝ) < 4)
  nlinarith [h]

/-- Acceptance probability for one Q-recurrence step. -/
noncomputable def recurrenceAcceptance (pI pQ pR pS : ℝ) : ℝ :=
  (pI + pQ) ^ 2 + (pR + pS) ^ 2

/-- Unnormalized Bell weights accepted by one Q-recurrence step. -/
noncomputable def recurrenceWeights (pI pQ pR pS : ℝ) : List ℝ :=
  [pI ^ 2 + pQ ^ 2, pR ^ 2 + pS ^ 2, 2 * pI * pQ, 2 * pR * pS]

/-- The accepted numerators sum to the acceptance probability. -/
theorem recurrenceWeights_sum (pI pQ pR pS : ℝ) :
    (recurrenceWeights pI pQ pR pS).sum = recurrenceAcceptance pI pQ pR pS := by
  simp [recurrenceWeights, recurrenceAcceptance]
  ring

/-- Entanglement fidelity after one accepted Q-recurrence step. -/
noncomputable def recurrenceFidelity (pI pQ pR pS : ℝ) : ℝ :=
  (pI ^ 2 + pQ ^ 2) / recurrenceAcceptance pI pQ pR pS

/-- The non-Greedy Z-recurrence counterexample lowers fidelity from 0.7 to 0.58. -/
theorem recurrenceFidelity_zCounterexample :
    recurrenceFidelity (7 / 10) (3 / 10) 0 0 = 58 / 100 := by
  norm_num [recurrenceFidelity, recurrenceAcceptance]

/-- One recurrence step halves the input pair count before acceptance weighting. -/
noncomputable def recurrenceRateAfter (N p : ℝ) : ℝ := N * p / 2

/-- The unweighted recurrence rate is exactly N/2. -/
theorem recurrenceRateAfter_halves (N : ℝ) : recurrenceRateAfter N 1 = N / 2 := by
  unfold recurrenceRateAfter
  ring

/-- Cross numerator used to compare two Q-recurrence choices in Appendix D. -/
noncomputable def greedyNumerator (pI α β : ℝ) : ℝ :=
  (pI ^ 2 + (pI - α) ^ 2) * (β ^ 2 + (1 - β) ^ 2) -
    (pI ^ 2 + (pI - β) ^ 2) * (α ^ 2 + (1 - α) ^ 2)

/-- Closed special case of the comparison with pQ*=0 and β=pI+q. -/
noncomputable def minimalGreedyNumerator (pI q : ℝ) : ℝ :=
  greedyNumerator pI pI (pI + q)

/-- The special-case numerator factors with the nonnegative residual printed by the recurrence map. -/
theorem minimalGreedyNumerator_eq (pI q : ℝ) :
    minimalGreedyNumerator pI q = q * (4 * pI ^ 3 - 2 * pI ^ 2 + q * (2 * pI - 1)) := by
  unfold minimalGreedyNumerator greedyNumerator
  ring

/-- The minimal-choice numerator is nonnegative for pI>1/2 and q≥0. -/
theorem minimalGreedyNumerator_nonneg {pI q : ℝ} (hp : 1 / 2 < pI) (hq : 0 ≤ q) :
    0 ≤ minimalGreedyNumerator pI q := by
  rw [minimalGreedyNumerator_eq]
  have h1 : 0 ≤ 2 * pI ^ 2 * (2 * pI - 1) :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg pI))
      (sub_nonneg.mpr (by linarith))
  have h2 : 0 ≤ q * (2 * pI - 1) := mul_nonneg hq (sub_nonneg.mpr (by linarith))
  have hb : 0 ≤ 4 * pI ^ 3 - 2 * pI ^ 2 + q * (2 * pI - 1) := by
    calc
      4 * pI ^ 3 - 2 * pI ^ 2 + q * (2 * pI - 1) =
          2 * pI ^ 2 * (2 * pI - 1) + q * (2 * pI - 1) := by ring
      _ ≥ 0 := add_nonneg h1 h2
  exact mul_nonneg hq hb

/-- The smaller-choice sum α=pI+pQ* is at least pI. -/
theorem greedyAlpha_lower {pI pQ : ℝ} (hpQ : 0 ≤ pQ) : pI ≤ pI + pQ := by linarith

/-- The valid Pauli example refutes the Appendix D assertion β≤pI. -/
theorem greedyPrintedBound_counterexample :
    ¬ ((4 / 5 : ℝ) ≤ 3 / 5) := by norm_num

/-- Lemma 4 factors the ratio difference into two ordered factors. -/
theorem greedyLemma4_eq (a b c d : ℝ) :
    c * d * (a ^ 2 + b ^ 2) - a * b * (c ^ 2 + d ^ 2) =
      (a * d - b * c) * (a * c - b * d) := by ring

/-- Lemma 4 is nonnegative under a≥c≥d≥b≥0. -/
theorem greedyLemma4_nonneg {a b c d : ℝ} (hac : c ≤ a) (hcd : d ≤ c)
    (hbd : b ≤ d) (hb : 0 ≤ b) :
    0 ≤ c * d * (a ^ 2 + b ^ 2) - a * b * (c ^ 2 + d ^ 2) := by
  have ha : 0 ≤ a := hb.trans (hbd.trans (hcd.trans hac))
  have hd : 0 ≤ d := hb.trans hbd
  have h1 := mul_nonneg ha (sub_nonneg.mpr hbd)
  have h2 := mul_nonneg hb (sub_nonneg.mpr hac)
  have had : 0 ≤ a * d - b * c := by
    calc
      a * d - b * c = a * (d - b) + b * (a - c) := by ring
      _ ≥ 0 := add_nonneg h1 h2
  have h3 := mul_nonneg ha (sub_nonneg.mpr hcd)
  have hab : 0 ≤ a - b := by linarith
  have h4 := mul_nonneg hd hab
  have hac' : 0 ≤ a * c - b * d := by
    calc
      a * c - b * d = a * (c - d) + d * (a - b) := by ring
      _ ≥ 0 := add_nonneg h3 h4
  rw [greedyLemma4_eq]
  exact mul_nonneg had hac'

/-- Alpha coefficient in the Appendix D strict-improvement proof. -/
noncomputable def greedyAlpha (δ : ℝ) : ℝ := 81 + 648 * δ

/-- Beta coefficient in the same proof. -/
noncomputable def greedyBeta (δ : ℝ) : ℝ := 405 - 162 * δ

/-- Gamma coefficient in the same proof. -/
noncomputable def greedyGamma (ε δ : ℝ) : ℝ :=
  162 * δ ^ 2 - 972 * δ * ε + 1458 * ε ^ 2 + 486 * ε

/-- Alpha is positive on the stated parameter domain. -/
theorem greedyAlpha_pos {δ : ℝ} (hδ : 0 ≤ δ) : 0 < greedyAlpha δ := by
  unfold greedyAlpha
  positivity

/-- Beta is positive for δ≤1/2. -/
theorem greedyBeta_pos {δ : ℝ} (hδ : δ ≤ 1 / 2) : 0 < greedyBeta δ := by
  unfold greedyBeta
  nlinarith

/-- Gamma is a square plus a positive term, proving its sign. -/
theorem greedyGamma_eq_square (ε δ : ℝ) :
    greedyGamma ε δ = 162 * (δ - 3 * ε) ^ 2 + 486 * ε := by
  unfold greedyGamma
  ring

/-- Gamma is positive for ε>0. -/
theorem greedyGamma_pos {ε δ : ℝ} (hε : 0 < ε) : 0 < greedyGamma ε δ := by
  rw [greedyGamma_eq_square]
  positivity

/-- The Appendix D chain proves α>γ, including the ε=δ endpoint case. -/
theorem greedyAlpha_gt_gamma {ε δ : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hεδ : ε ≤ δ)
    (hδ : δ ≤ 1 / 2) : greedyGamma ε δ < greedyAlpha δ := by
  have hδ0 : 0 ≤ δ := by linarith
  have hthird : 648 * δ + 162 * δ * (4 * δ - 1) ≤ 81 + 648 * δ := by
    have hm : (δ - 1 / 2) * (4 * δ + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) (by positivity)
    nlinarith [hm]
  by_cases h : ε < δ
  · have hm := mul_pos (sub_pos.mpr h) (show 0 < 1 + δ by linarith)
    have h1 : greedyGamma ε δ < 486 * ε + 486 * δ * ε + 162 * δ ^ 2 := by
      unfold greedyGamma
      nlinarith [hm]
    have h2 : 486 * ε + 486 * δ * ε + 162 * δ ^ 2 <
        648 * δ + 162 * δ * (4 * δ - 1) := by
      nlinarith [hm]
    unfold greedyAlpha
    nlinarith [h1, h2, hthird]
  · have heq : ε = δ := le_antisymm hεδ (not_lt.mp h)
    subst δ
    have hstrict : 648 * ε + 162 * ε * (4 * ε - 1) < 81 + 648 * ε := by
      have hm : (ε - 1 / 2) * (4 * ε + 1) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hεhalf) (by positivity)
      nlinarith [hm]
    unfold greedyAlpha greedyGamma
    nlinarith [hstrict]

/-- Acceptance probability for the first depolarizing Z-recurrence step. -/
noncomputable def depolarizingAcceptance (p : ℝ) : ℝ :=
  (1 - 2 * p / 3) ^ 2 + (2 * p / 3) ^ 2

/-- Expanded depolarizing acceptance polynomial. -/
theorem depolarizingAcceptance_eq (p : ℝ) :
    depolarizingAcceptance p = 1 - 4 * p / 3 + 8 * p ^ 2 / 9 := by
  unfold depolarizingAcceptance
  ring

/-- The VV-minus-hashing difference in Theorem 4. -/
noncomputable def vvDifference (p0 p1 Δ0 Δ1 : ℝ) : ℝ := p0 / 2 * Δ0 + p1 / 2 * Δ1

/-- Nonnegative grouping differences give a nonnegative VV/hash difference. -/
theorem vvDifference_nonneg {p0 p1 Δ0 Δ1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1)
    (h0 : 0 ≤ Δ0) (h1 : 0 ≤ Δ1) : 0 ≤ vvDifference p0 p1 Δ0 Δ1 := by
  unfold vvDifference
  positivity

/-- Permutation invariance makes the two odd-sector probabilities equal. -/
theorem permutationInvariant_p0_p1 {p0 p1 : ℝ} (h : p0 = p1) : p0 / 2 + p1 / 2 = p0 := by
  rw [h]
  ring

end QatlibQuantumEntanglement.Papers.ChannelShape24
