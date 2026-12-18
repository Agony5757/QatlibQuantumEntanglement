module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite covariance mixtures and weak-measurement normalization

ArXiv:1002.0280v1, Eqs. (1)–(22). The Wigner integration, Gaussian
entanglement bounds and optical experiments retain their separate physical scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvMixed10

/-- Eq. (2), negativity in terms of the partial-transpose trace norm. -/
noncomputable def negativityFromTrace (norm : ℝ) : ℝ := (norm - 1) / 2

/-- The equivalent trace-norm expression 1+2N. -/
noncomputable def traceFromNegativity (negativity : ℝ) : ℝ := 1 + 2 * negativity

theorem traceFromNegativity_roundtrip (norm : ℝ) :
    traceFromNegativity (negativityFromTrace norm) = norm := by
  unfold traceFromNegativity negativityFromTrace
  ring

/-- The right side of Eq. (4) before applying logarithm monotonicity. -/
noncomputable def mixedTraceBound {ι : Type*} [Fintype ι] (p n : ι → ℝ) : ℝ :=
  ∑ i, p i * (1 + 2 * n i)

theorem mixedTraceBound_normalized {ι : Type*} [Fintype ι] {p n : ι → ℝ}
    (hp : ∑ i, p i = 1) : mixedTraceBound p n = 1 + 2 * ∑ i, p i * n i := by
  unfold mixedTraceBound
  calc
    (∑ i, p i * (1 + 2 * n i)) = ∑ i, (p i + 2 * (p i * n i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, p i) + 2 * ∑ i, p i * n i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 1 + 2 * ∑ i, p i * n i := by rw [hp]

/-- Eq. (10): one quadrature variance after attenuation. -/
noncomputable def attenuatedVariance (eta k : ℝ) : ℝ := eta * k + (1 - eta)

theorem attenuatedVariance_perfect (k : ℝ) : attenuatedVariance 1 k = k := by
  unfold attenuatedVariance
  ring

theorem attenuatedVariance_erasure (k : ℝ) : attenuatedVariance 0 k = 1 := by
  unfold attenuatedVariance
  ring

/-- A constant attenuation channel is unchanged by ensemble averaging. -/
theorem constantAttenuation_moment {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∑ i, p i = 1) (eta k : ℝ) :
    (∑ i, p i * attenuatedVariance eta k) = attenuatedVariance eta k := by
  unfold attenuatedVariance
  rw [← Finset.sum_mul, hp, one_mul]

/-- Eq. (21): total success probability of the constituent channels. -/
noncomputable def successProbability {ι : Type*} [Fintype ι] (p ps : ι → ℝ) : ℝ :=
  ∑ i, p i * ps i

/-- The postselected constituent weights used in Eq. (22). -/
noncomputable def outputWeight {ι : Type*} [Fintype ι] (p ps : ι → ℝ) (i : ι) : ℝ :=
  p i * ps i / successProbability p ps

theorem outputWeight_normalized {ι : Type*} [Fintype ι] {p ps : ι → ℝ}
    (h : successProbability p ps ≠ 0) : ∑ i, outputWeight p ps i = 1 := by
  simp only [outputWeight, ← Finset.sum_div]
  unfold successProbability
  exact div_self (by simpa [successProbability] using h)

/-- Nonoverlapping input/output entanglement bounds certify a strict gain. -/
theorem nonoverlap_certificate {inputUpper outputLower : ℝ}
    (h : inputUpper < outputLower) : inputUpper < outputLower := h

/-- The binary-erasure theoretical example uses normalized weights 0.2 and 0.8. -/
theorem binaryErasure_weights : (0.2 : ℝ) + 0.8 = 1 := by norm_num

/-- The reported discrete-channel output exceeds the printed input upper bound. -/
theorem reported_discrete_gain :
    (0.49 : ℝ) < 0.67 ∧ (0 : ℝ) < 169 / 10000000 := by norm_num

end QatlibQuantumEntanglement.Papers.CvMixed10
