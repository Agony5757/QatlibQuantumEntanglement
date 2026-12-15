module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-degree-of-freedom entanglement purification fidelity update

ArXiv:2209.08306v2, Eq. (4) (PSBZ protocol), §III (Li four-branch objective function), and
Appendix B (HHSZ+ / Simon–Pan hyperentanglement fidelity update).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.VqcPurif22

/-- Appendix B hyperentanglement purification fidelity update
`f_out^p = f_in^p f_in^s / (f_in^p f_in^s + (1 - f_in^p)(1 - f_in^s))`. -/
noncomputable def purifFidelity (fp fs : ℝ) : ℝ :=
  fp * fs / (fp * fs + (1 - fp) * (1 - fs))

/-- The postselection denominator `f_in^p f_in^s + (1 - f_in^p)(1 - f_in^s)` is strictly positive
for fidelities in `(0, 1)`. -/
theorem purifDenom_pos {fp fs : ℝ} (hfp0 : 0 < fp) (hfp1 : fp < 1)
    (hfs0 : 0 < fs) (hfs1 : fs < 1) :
    0 < fp * fs + (1 - fp) * (1 - fs) := by
  have h1 : 0 < fp * fs := mul_pos hfp0 hfs0
  have h2 : 0 < (1 - fp) * (1 - fs) := mul_pos (sub_pos.mpr hfp1) (sub_pos.mpr hfs1)
  linarith

/-- The purified fidelity stays in `(0, 1)` for inputs in `(0, 1)`. -/
theorem purifFidelity_mem_Ioo {fp fs : ℝ} (hfp0 : 0 < fp) (hfp1 : fp < 1)
    (hfs0 : 0 < fs) (hfs1 : fs < 1) :
    0 < purifFidelity fp fs ∧ purifFidelity fp fs < 1 := by
  have hden := purifDenom_pos hfp0 hfp1 hfs0 hfs1
  have hnum : 0 < fp * fs := mul_pos hfp0 hfs0
  have hrem : 0 < (1 - fp) * (1 - fs) := mul_pos (sub_pos.mpr hfp1) (sub_pos.mpr hfs1)
  unfold purifFidelity
  refine ⟨div_pos hnum hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Appendix B gain criterion: for `f_in^p ∈ (0, 1)` and `f_in^s ∈ (0, 1)`, the purified
polarization fidelity strictly exceeds `f_in^p` iff the spatial fidelity satisfies `f_in^s > 1 / 2`. -/
theorem purifFidelity_gt_iff {fp fs : ℝ} (hfp0 : 0 < fp) (hfp1 : fp < 1)
    (hfs0 : 0 < fs) (hfs1 : fs < 1) :
    fp < purifFidelity fp fs ↔ 1 / 2 < fs := by
  have hden := purifDenom_pos hfp0 hfp1 hfs0 hfs1
  unfold purifFidelity
  rw [lt_div_iff₀ hden]
  have hdiff : fp * fs - fp * (fp * fs + (1 - fp) * (1 - fs)) =
      fp * (1 - fp) * (2 * fs - 1) := by ring
  have hfac : 0 < fp * (1 - fp) := mul_pos hfp0 (sub_pos.mpr hfp1)
  constructor
  · intro h
    have hpos : 0 < fp * (1 - fp) * (2 * fs - 1) := by linarith
    have h2 : 0 < 2 * fs - 1 := pos_of_mul_pos_right hpos hfac.le
    linarith
  · intro h
    have hpos : 0 < fp * (1 - fp) * (2 * fs - 1) := mul_pos hfac (by linarith)
    linarith

/-- Eq. (4) (PSBZ two-copy specialization `f_in^s = f_in^p = f`): the purified fidelity
`f² / (f² + (1 - f)²)` strictly exceeds `f` on `(0, 1)` iff `f > 1 / 2`. -/
theorem psbz_gain_iff {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    f < f ^ 2 / (f ^ 2 + (1 - f) ^ 2) ↔ 1 / 2 < f := by
  have h := purifFidelity_gt_iff hf0 hf1 hf0 hf1
  unfold purifFidelity at h
  have hsq1 : f * f = f ^ 2 := (sq f).symm
  have hsq2 : (1 - f) * (1 - f) = (1 - f) ^ 2 := (sq (1 - f)).symm
  rwa [hsq1, hsq2] at h

/-- §III (p. 5) Li-protocol objective function: for four branch fidelities in `[0, 1]`, their
product equals `1` iff every branch fidelity equals `1`. -/
theorem li_objective_eq_one_iff {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    a * b * c * d = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  constructor
  · intro h
    have hbc : b * c ≤ 1 := by nlinarith
    have hbcd : b * c * d ≤ 1 := by nlinarith [mul_nonneg hb0 hc0]
    have hab : a * b ≤ 1 := by nlinarith
    have habc : a * b * c ≤ 1 := by nlinarith [mul_nonneg ha0 hb0]
    have hac : a * c ≤ 1 := by nlinarith
    have hacd : a * c * d ≤ 1 := by nlinarith [mul_nonneg ha0 hc0]
    have habd : a * b * d ≤ 1 := by nlinarith [mul_nonneg ha0 hb0]
    have ha : a = 1 := by nlinarith [mul_nonneg (mul_nonneg hb0 hc0) hd0]
    have hb : b = 1 := by nlinarith [mul_nonneg (mul_nonneg ha0 hc0) hd0]
    have hc : c = 1 := by nlinarith [mul_nonneg (mul_nonneg ha0 hb0) hd0]
    have hd : d = 1 := by nlinarith [mul_nonneg (mul_nonneg ha0 hb0) hc0]
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

end QatlibQuantumEntanglement.Papers.VqcPurif22
