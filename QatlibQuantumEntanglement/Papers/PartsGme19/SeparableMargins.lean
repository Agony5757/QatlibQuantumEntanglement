module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GME certification from separable two-qubit marginals

ArXiv:2008.01599v1. Exact ideal eigenvalue, purity, noise-affinity and reported sign
certificates are kept separate from the numerical SDP witness matrix.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.PartsGme19

/-- Common least partial-transpose eigenvalue of the ideal two-qubit marginals. -/
noncomputable def marginalBeta : ℝ := (5 - 2 * Real.sqrt 6) / 27

/-- The least eigenvalue is strictly positive. -/
theorem marginalBeta_pos : 0 < marginalBeta := by
  have hs : Real.sqrt 6 < 5 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold marginalBeta
  linarith

/-- A certified decimal interval for the marginal eigenvalue. -/
theorem marginalBeta_interval : (3 / 1000 : ℝ) < marginalBeta ∧ marginalBeta < 4 / 1000 := by
  have hlo : (2.449 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 6 < 2.45 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold marginalBeta
  constructor <;> linarith

/-- The two orthogonal pure components give ideal purity `5/9`. -/
theorem ideal_mixture_purity : (2 / 3 : ℝ) ^ 2 + (1 / 3) ^ 2 = 5 / 9 := by
  norm_num

/-- The two components of `xi` are normalized. -/
theorem xi_normalization : (1 / 3 : ℝ) + 2 / 3 = 1 := by
  norm_num

/-- Witness expectation after adding three-qubit white noise with `Tr W=1`. -/
noncomputable def noisyWitness (p w : ℝ) : ℝ := p * w + (1 - p) / 8

/-- The witness value is affine in the visibility. -/
theorem noisyWitness_affine (p w : ℝ) :
    noisyWitness p w - w = (1 - p) * (1 / 8 - w) := by
  unfold noisyWitness
  ring

/-- Two-qubit marginal eigenvalue after adding global white noise. -/
noncomputable def noisyEigen (p beta : ℝ) : ℝ := p * beta + (1 - p) / 4

/-- White noise strictly increases a sub-maximal marginal eigenvalue when `p<1`. -/
theorem noisyEigen_increases {p beta : ℝ} (hp : p < 1) (hb : beta < 1 / 4) :
    beta < noisyEigen p beta := by
  have hp' : 0 < 1 - p := sub_pos.mpr hp
  have hb' : 0 < 1 / 4 - beta := sub_pos.mpr hb
  unfold noisyEigen
  nlinarith [mul_pos hp' hb']

/-- Noisy marginal eigenvalues stay nonnegative in the physical interval. -/
theorem noisyEigen_nonneg {p beta : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 ≤ beta) :
    0 ≤ noisyEigen p beta := by
  unfold noisyEigen
  positivity

/-- The critical visibility computed from the reported ideal witness value. -/
noncomputable def criticalVisibility : ℝ := (1 / 8) / (1 / 8 - (-198 / 10000))

/-- Exact critical visibility and white-noise fraction for the reported ideal value. -/
theorem criticalVisibility_value : criticalVisibility = 625 / 724 ∧
    1 - criticalVisibility = 99 / 724 := by
  constructor <;> norm_num [criticalVisibility]

/-- The reported tolerance is approximately thirteen-point-seven percent. -/
theorem criticalNoise_interval :
    (136 / 1000 : ℝ) < 1 - criticalVisibility ∧ 1 - criticalVisibility < 138 / 1000 := by
  norm_num [criticalVisibility]

/-- The experimental visibility gives a negative ideal-model witness expectation. -/
theorem experiment_witness_negative :
    noisyWitness (868 / 1000) (-198 / 10000) < 0 := by
  norm_num [noisyWitness]

/-- The reported experimental witness error interval is strictly negative. -/
theorem experimental_witness_interval_negative :
    ((-25 / 10 - 16 / 10 : ℝ) / 1000 < 0) ∧ ((-25 / 10 + 16 / 10 : ℝ) / 1000 < 0) := by
  constructor <;> norm_num

/-- All three tabulated experimental marginal minima are positive. -/
theorem experimental_marginals_positive :
    (0 : ℝ) < (235 : ℝ) / 10000 ∧ (0 : ℝ) < (94 : ℝ) / 10000 ∧
      (0 : ℝ) < (212 : ℝ) / 10000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Resource counts for the CCZ gate, tomography and Monte Carlo sample. -/
theorem experimental_resource_counts :
    (0 : ℝ) < 1 / 9 ∧ 6 ^ 3 = 216 ∧ 10 ^ 4 = 10000 := by
  norm_num

end QatlibQuantumEntanglement.Papers.PartsGme19
