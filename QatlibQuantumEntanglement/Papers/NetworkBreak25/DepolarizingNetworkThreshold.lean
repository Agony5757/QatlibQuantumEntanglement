module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Repeated depolarizing factors in the linear-network criterion

Mukherjee and Ganguly, arXiv:2510.26417v1, §IV, Eqs. (32) and (35).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NetworkBreak25

open Matrix

/-- The trace-linear extension of the single-qubit depolarizing map. -/
noncomputable def depolarize (q : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - q : ℝ) : ℂ) • A + ((q : ℂ) * A.trace / 2) • 1

/-- All traceless qubit operators acquire exactly the same scale. -/
theorem depolarize_traceless (q : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.trace = 0) :
    depolarize q A = ((1 - q : ℝ) : ℂ) • A := by
  simp [depolarize, h]

/-- Reapplying the trace-linear map yields the kth power on traceless directions. -/
theorem repeated_traceless (q : ℝ) (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A.trace = 0) :
    (depolarize q)^[k] A = (((1 - q : ℝ) : ℂ) ^ k) • A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, depolarize_traceless]
    · rw [smul_smul, pow_succ']
    · simp [Matrix.trace_smul, h]

/-- For a positive number of channel uses, the scalar factor cutoff is
equivalent to the paper's closed noise threshold. -/
theorem network_cutoff_iff (q : ℝ) (hq : q ≤ 1) (k : ℕ) (hk : 0 < k) :
    (1 - q) ^ k ≤ (1 / 2 : ℝ) ↔ 1 - (1 / 2 : ℝ) ^ ((k : ℝ)⁻¹) ≤ q := by
  have hroot := Real.le_rpow_inv_iff_of_pos (sub_nonneg.mpr hq)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 < (k : ℝ) by exact_mod_cast hk)
  rw [Real.rpow_natCast] at hroot
  exact hroot.symm.trans ⟨fun h => by linarith, fun h => by linarith⟩

end QatlibQuantumEntanglement.Papers.NetworkBreak25
