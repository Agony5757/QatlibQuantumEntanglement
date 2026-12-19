module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Device-independent GME witnesses from Bell-test coverings

ArXiv:2108.12764v1, Eqs. (3)–(7) and (10)–(15). The minimal and full covering bounds are proved
and ordered. The general covering formula and the min-cut/edge-count inequality give optimality
of the full covering, with the ring as a saturation case. The GME-weight lower bound follows from
a convex score decomposition. Exact CHSH evaluations reproduce the printed numerical bounds and
reported GME weights. The experimental error model and post-selection statistics are not included.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.DiCertGme21

/-- Biseparable score bound for a minimal covering by `N−1` edges. -/
noncomputable def minimalCoverBound (n bL bQ : ℝ) : ℝ := bQ - (bQ - bL) / (n - 1)

/-- Biseparable score bound for the full covering. -/
noncomputable def fullCoverBound (n bL bQ : ℝ) : ℝ := bQ - 2 * (bQ - bL) / n

/-- Biseparable score bound for an arbitrary covering with a prescribed min-cut. -/
noncomputable def coveringBound (edges mincut bL bQ : ℝ) : ℝ :=
  bQ - (mincut / edges) * (bQ - bL)

theorem minimalCoverBound_eq_average (n bL bQ : ℝ) (hn : n ≠ 1) :
    minimalCoverBound n bL bQ = ((n - 2) * bQ + bL) / (n - 1) := by
  unfold minimalCoverBound
  have hn' : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  field_simp
  ring

theorem fullCoverBound_eq_average (n bL bQ : ℝ) (hn : n ≠ 0) :
    fullCoverBound n bL bQ = ((n - 2) * bQ + 2 * bL) / n := by
  unfold fullCoverBound
  field_simp
  ring

theorem fullCoverBound_eq_three (bL bQ : ℝ) :
    fullCoverBound 3 bL bQ = (bQ + 2 * bL) / 3 := by
  rw [fullCoverBound_eq_average 3 bL bQ (by norm_num)]
  ring

/-- The labelled three-term biseparable example (5) saturates the `N=3` full-covering bound. -/
theorem labelledExample_saturates (bL bQ : ℝ) :
    (1 / 3) * bQ + (2 / 3) * bL = fullCoverBound 3 bL bQ := by
  rw [fullCoverBound_eq_three]
  ring

/-- The full covering gives a strictly stronger test than the minimal covering for `N>2`. -/
theorem fullCoverBound_lt_minimalCoverBound {n bL bQ : ℝ}
    (hn : 2 < n) (hb : bL < bQ) : fullCoverBound n bL bQ < minimalCoverBound n bL bQ := by
  unfold fullCoverBound minimalCoverBound
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hd : 0 < bQ - bL := sub_pos.mpr hb
  have hfrac : 2 * (bQ - bL) / n > (bQ - bL) / (n - 1) := by
    rw [gt_iff_lt, div_lt_div_iff₀ hn1 hn0]
    nlinarith
  linarith

theorem local_lt_fullCoverBound {n bL bQ : ℝ} (hn : 2 < n) (hb : bL < bQ) :
    bL < fullCoverBound n bL bQ := by
  rw [fullCoverBound_eq_average n bL bQ (by linarith)]
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < n)]
  nlinarith

theorem minimalCoverBound_lt_quantum {n bL bQ : ℝ} (hn : 1 < n) (hb : bL < bQ) :
    minimalCoverBound n bL bQ < bQ := by
  unfold minimalCoverBound
  have h : 0 < (bQ - bL) / (n - 1) := div_pos (sub_pos.mpr hb) (by linarith)
  linarith

/-- The min-cut/minimum-degree and handshake estimates imply `mincut/|E| ≤ 2/N`. -/
theorem mincut_ratio_le {n edges mincut : ℝ} (hn : 0 < n) (he : 0 < edges)
    (h : mincut * n ≤ 2 * edges) : mincut / edges ≤ 2 / n := by
  rw [div_le_div_iff₀ he hn]
  nlinarith

/-- Full coverings minimize the biseparable bound among coverings satisfying the min-cut estimate. -/
theorem fullCoverBound_le_coveringBound {n edges mincut bL bQ : ℝ}
    (hn : 0 < n) (he : 0 < edges) (h : mincut * n ≤ 2 * edges) (hb : bL ≤ bQ) :
    fullCoverBound n bL bQ ≤ coveringBound edges mincut bL bQ := by
  unfold fullCoverBound coveringBound
  have hr := mincut_ratio_le hn he h
  have hd : 0 ≤ bQ - bL := sub_nonneg.mpr hb
  have hm := mul_le_mul_of_nonneg_right hr hd
  have hsub := sub_le_sub_left hm bQ
  convert hsub using 1
  ring

/-- Every ring covering has `|E|=N` and min-cut two, hence saturates the full-covering formula. -/
theorem ringCovering_saturation {n bL bQ : ℝ} (_hn : n ≠ 0) :
    coveringBound n 2 bL bQ = fullCoverBound n bL bQ := by
  unfold coveringBound fullCoverBound
  ring

/-- Device-independent lower bound on the fully connected weight in Eq. (7). -/
noncomputable def gmeWeightLower (observed biseparable quantum : ℝ) : ℝ :=
  (observed - biseparable) / (quantum - biseparable)

/-- If the biseparable branch scores at most `b`, an observed score `s` forces the stated lower
bound on the weight `p` of a branch whose score is at most `q`. -/
theorem gmeWeightLower_le_weight {p q s observed biseparable : ℝ}
    (_hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : biseparable < q) (hs : s ≤ biseparable)
    (hobs : observed ≤ p * q + (1 - p) * s) :
    gmeWeightLower observed biseparable q ≤ p := by
  unfold gmeWeightLower
  rw [div_le_iff₀ (sub_pos.mpr hq)]
  have hps : (1 - p) * s ≤ (1 - p) * biseparable :=
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp1)
  have h1 : observed ≤ p * q + (1 - p) * biseparable := hobs.trans (by linarith)
  nlinarith [_hp]

/-- CHSH local and quantum bounds. -/
noncomputable def chshLocal : ℝ := 2
noncomputable def chshQuantum : ℝ := 2 * Real.sqrt 2

theorem sqrtTwo_bounds : 141421 / 100000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

/-- The three printed CHSH biseparable bounds have the claimed exact expressions. -/
theorem chsh_printed_bounds :
    25515 / 10000 < minimalCoverBound 4 chshLocal chshQuantum ∧
      minimalCoverBound 4 chshLocal chshQuantum < 25525 / 10000 ∧
      24135 / 10000 < fullCoverBound 4 chshLocal chshQuantum ∧
      fullCoverBound 4 chshLocal chshQuantum < 24145 / 10000 ∧
      22755 / 10000 < fullCoverBound 3 chshLocal chshQuantum ∧
      fullCoverBound 3 chshLocal chshQuantum < 22765 / 10000 := by
  unfold minimalCoverBound fullCoverBound chshLocal chshQuantum
  have h := sqrtTwo_bounds
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The reported four-photon GHZ and cluster observations give the printed GME weights. -/
theorem reported_gme_weights :
    5975 / 10000 < gmeWeightLower (2662 / 1000) (Real.sqrt 2 + 1) chshQuantum ∧
      gmeWeightLower (2662 / 1000) (Real.sqrt 2 + 1) chshQuantum < 5985 / 10000 ∧
      4965 / 10000 < gmeWeightLower (2620 / 1000) (Real.sqrt 2 + 1) chshQuantum ∧
      gmeWeightLower (2620 / 1000) (Real.sqrt 2 + 1) chshQuantum < 4985 / 10000 := by
  unfold gmeWeightLower chshQuantum
  have h := sqrtTwo_bounds
  have hd : 0 < Real.sqrt 2 - 1 := by linarith [h.1]
  have heq1 : 2 * Real.sqrt 2 - (Real.sqrt 2 + 1) = Real.sqrt 2 - 1 := by ring
  have heq2 : 2662 / 1000 - (Real.sqrt 2 + 1) = 831 / 500 - Real.sqrt 2 := by norm_num; ring
  have heq3 : 2620 / 1000 - (Real.sqrt 2 + 1) = 81 / 50 - Real.sqrt 2 := by norm_num; ring
  rw [heq1, heq2, heq3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]
    nlinarith
  · rw [div_lt_iff₀ hd]
    nlinarith
  · rw [lt_div_iff₀ hd]
    nlinarith
  · rw [div_lt_iff₀ hd]
    nlinarith

end QatlibQuantumEntanglement.Papers.DiCertGme21
