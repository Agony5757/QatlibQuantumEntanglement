module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fidelity updates for Rains' two isotropic-state protocols

ArXiv:quant-ph/9809078v2, p. 7 and Lemma 2: local subspace projection followed by partial
tracing over a tensor factor reduces output dimension with explicit fidelity formulas.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RigorousDist98

/-- The printed fidelity after the first local subspace-projection protocol. -/
noncomputable def projectionFidelity (K k F : ℝ) : ℝ :=
  (k / K) * F + (K - k) * ((1 - F) * k * (k + K) + K ^ 2 - 1) /
    (k ^ 2 * K * (K ^ 2 - 1))

/-- Fidelity computed directly from successful projection and failure replacement by white noise. -/
noncomputable def directProjectionFidelity (K k a : ℝ) : ℝ :=
  (k / K) * a + (1 - a * (k / K)) / k ^ 2

/-- Isotropic weight `a` corresponding to fidelity `F` in dimension `K`. -/
noncomputable def isotropicWeight (K F : ℝ) : ℝ := (K ^ 2 * F - 1) / (K ^ 2 - 1)

/-- The printed formula is exactly the direct projection/white-noise calculation. -/
theorem projectionFidelity_eq_direct {K k F : ℝ} (hK : 1 < K) (hk : 0 < k) :
    projectionFidelity K k F = directProjectionFidelity K k (isotropicWeight K F) := by
  have hK0 : K ≠ 0 := by linarith
  have hk0 : k ≠ 0 := by linarith
  have hK2 : K ^ 2 - 1 ≠ 0 := by nlinarith
  unfold projectionFidelity directProjectionFidelity isotropicWeight
  field_simp
  ring

/-- A pure maximally entangled input gives the success-plus-white-noise fidelity. -/
theorem projectionFidelity_at_one {K k : ℝ} (hK : 1 < K) (hk : 0 < k) :
    projectionFidelity K k 1 = k / K + (1 - k / K) / k ^ 2 := by
  rw [projectionFidelity_eq_direct hK hk]
  have hK2 : K ^ 2 - 1 ≠ 0 := by nlinarith
  unfold directProjectionFidelity isotropicWeight
  field_simp

/-- Fidelity after tracing out a factor of dimension `K/k` in the second protocol. -/
noncomputable def partialTraceFidelity (K k F : ℝ) : ℝ :=
  F + (1 - F) * (K ^ 2 - k ^ 2) / ((K ^ 2 - 1) * k ^ 2)

/-- Partial tracing does not reduce the fidelity lower bound in the stated dimension range. -/
theorem partialTraceFidelity_ge {K k F : ℝ} (hK : 1 < K) (hk : 0 < k) (hkK : k ≤ K)
    (_hF0 : 0 ≤ F) (hF1 : F ≤ 1) : F ≤ partialTraceFidelity K k F := by
  have hnum : 0 ≤ (1 - F) * (K ^ 2 - k ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hF1) (by nlinarith)
  have hden : 0 < (K ^ 2 - 1) * k ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos hk)
  unfold partialTraceFidelity
  have hfrac : 0 ≤ (1 - F) * (K ^ 2 - k ^ 2) / ((K ^ 2 - 1) * k ^ 2) :=
    div_nonneg hnum hden.le
  linarith

/-- Partial tracing preserves a pure maximally entangled input. -/
theorem partialTraceFidelity_at_one (K k : ℝ) : partialTraceFidelity K k 1 = 1 := by
  simp [partialTraceFidelity]

end QatlibQuantumEntanglement.Papers.RigorousDist98
