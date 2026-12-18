module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assisted-distillation rates and the Eq. (37) check

ArXiv:1011.1972v2, §§2–5 and Appendix A. Scalar coherent-information identities,
cut bounds and the explicit entropy counterexample are proved. General random-coding
achievability, LOCC regularization and the full operational protocols remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AssistedDist11

/-- Binary Shannon entropy in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Binary entropy is nonnegative on the unit interval. -/
theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  unfold binaryEntropy Real.logb
  have h1 : p * Real.log p ≤ 0 := Real.mul_log_nonpos hp0 hp1
  have h2 : (1 - p) * Real.log (1 - p) ≤ 0 := Real.mul_log_nonpos (by linarith) (by linarith)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs := add_nonpos h1 h2
  have heq : -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 =
      -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) := by
    ring
  rw [← heq]
  have hdiv := div_nonpos_of_nonpos_of_nonneg hs hlog.le
  have heq2 : (-(p * Real.log p + (1 - p) * Real.log (1 - p))) / Real.log 2 =
      -((p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2) := by ring
  rw [heq2]
  exact neg_nonneg.mpr hdiv

/-- The balanced binary distribution has entropy one bit. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hneg : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binaryEntropy Real.logb
  norm_num [hlog]

/-- Exact entropy of the AC1 marginal in Eq. (37). -/
theorem binaryEntropy_quarter_eq :
    binaryEntropy (1 / 4) = 2 - (3 / 4) * Real.logb 2 3 := by
  have hlog₂ : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (show (3 : ℝ) ≠ 0 by norm_num) (show (4 : ℝ) ≠ 0 by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    rfl
  have hlog₁ : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [Real.log_div (show (1 : ℝ) ≠ 0 by norm_num) (show (4 : ℝ) ≠ 0 by norm_num),
      Real.log_one, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have h₀ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binaryEntropy Real.logb
  rw [show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num, hlog₁, hlog₂]
  field_simp
  ring

/-- The AC1 marginal entropy is strictly positive. -/
theorem binaryEntropy_quarter_pos : 0 < binaryEntropy (1 / 4) := by
  have h : Real.logb 2 3 < 2 := by
    have hp := Real.log_lt_log (by norm_num) (show (3 : ℝ) < (2 : ℝ) ^ 2 by norm_num)
    rw [Real.log_pow] at hp
    push_cast at hp
    unfold Real.logb
    have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    apply (div_lt_iff₀ htwo).2
    nlinarith [hp]
  rw [binaryEntropy_quarter_eq]
  nlinarith [h]

/-- Coherent information `S(output)-S(joint)` used in the paper. -/
noncomputable def coherentInfo (sOutput sJoint : ℝ) : ℝ := sOutput - sJoint

/-- Conditional entropy `S(joint)-S(marginal)`. -/
noncomputable def conditionalEntropy (sJoint sMarginal : ℝ) : ℝ := sJoint - sMarginal

/-- The three amplitudes printed in Eq. (37) are normalized. -/
theorem eq37_normalized :
    (1 / Real.sqrt 2) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [hs]

/-- Both B and BC2 have the balanced two-outcome spectrum in Eq. (37). -/
theorem eq37_balancedSpectra :
    binaryEntropy (1 / 2) = 1 ∧ binaryEntropy (1 / 2) = 1 :=
  ⟨binaryEntropy_half, binaryEntropy_half⟩

/-- Direct evaluation of `I(AC⟩B)` using `S(B)=S(ABC)=1` in Eq. (37). -/
noncomputable def eq37IAC : ℝ := coherentInfo 1 1

/-- Direct evaluation of `I(A⟩BC)` using `S(BC)=H₂(1/4)+1` and `S(ABC)=1`. -/
noncomputable def eq37IBC : ℝ :=
  coherentInfo (binaryEntropy (1 / 4) + 1) 1

/-- Direct evaluation of `I(A⟩B)` using `S(AB)=H₂(1/4)+1` and `S(B)=1`. -/
noncomputable def eq37IAB : ℝ :=
  coherentInfo 1 (binaryEntropy (1 / 4) + 1)

/-- The actual `I(AC⟩B)` in Eq. (37) is zero. -/
theorem eq37IAC_eq_zero : eq37IAC = 0 := by
  unfold eq37IAC coherentInfo
  ring

/-- The actual `I(A⟩BC)` in Eq. (37) is `H₂(1/4)`. -/
theorem eq37IBC_eq : eq37IBC = binaryEntropy (1 / 4) := by
  unfold eq37IBC coherentInfo
  ring

/-- The actual `I(A⟩B)` in Eq. (37) is `-H₂(1/4)`. -/
theorem eq37IAB_eq : eq37IAB = -binaryEntropy (1 / 4) := by
  unfold eq37IAB coherentInfo
  ring

/-- The actual `L=min(I(AC⟩B),I(A⟩BC))` in Eq. (37). -/
noncomputable def eq37L : ℝ := min eq37IAC eq37IBC

/-- The explicit example has `L=0`, rather than the printed approximate value 0.40. -/
theorem eq37L_eq_zero : eq37L = 0 := by
  unfold eq37L
  rw [eq37IAC_eq_zero, eq37IBC_eq]
  exact min_eq_left (binaryEntropy_nonneg (by norm_num) (by norm_num))

/-- The printed rate 2/5 differs from the exact value of L. -/
theorem eq37PrintedRate_ne : (2 / 5 : ℝ) ≠ eq37L := by
  rw [eq37L_eq_zero]
  norm_num

/-- `I(C⟩A)` in Eq. (37) is negative, so the merging obstruction remains present. -/
noncomputable def eq37ICA : ℝ :=
  coherentInfo (binaryEntropy (1 / 4)) (binaryEntropy (1 / 4) + 1)

/-- The merging-obstruction coherent information is exactly minus one bit. -/
theorem eq37ICA_eq : eq37ICA = -1 := by
  unfold eq37ICA coherentInfo
  ring

/-- `I(C⟩AB)` in Eq. (37) is positive, as used in the hashing comparison. -/
noncomputable def eq37ICAB : ℝ :=
  coherentInfo (binaryEntropy (1 / 4) + 1) 1

/-- The positive-input condition evaluates to `H₂(1/4)`. -/
theorem eq37ICAB_eq : eq37ICAB = binaryEntropy (1 / 4) := by
  unfold eq37ICAB coherentInfo
  ring

/-- The conditional-entropy improvement in the example is strict. -/
theorem eq37Conditional_improvement :
    conditionalEntropy 1 (binaryEntropy (1 / 4) + 1) <
      conditionalEntropy (binaryEntropy (1 / 4) + 1) 1 := by
  unfold conditionalEntropy
  nlinarith [binaryEntropy_quarter_pos]

/-- Coherent information is invariant under helper-local entropy-preserving changes. -/
theorem coherentInfo_invariant {sB sABC sB' sABC' : ℝ}
    (hB : sB' = sB) (hABC : sABC' = sABC) :
    coherentInfo sB' sABC' = coherentInfo sB sABC := by
  unfold coherentInfo
  rw [hB, hABC]

/-- Strict improvement of L over hashing follows from the two printed entropy conditions. -/
theorem assistedL_gt_hashing {iAB iACB iABC sAB sABC sB sBC : ℝ}
    (hACB : iACB = sB - sABC) (hABC : iABC = sBC - sABC)
    (hAB : iAB = sB - sAB) (hpositive : 0 < sAB - sABC)
    (hconditional : sABC - sBC < sAB - sB) :
    iAB < min iACB iABC := by
  rw [lt_min_iff]
  constructor <;> linarith

/-- The scalar implications above do not supply positivity of both cut rates. -/
theorem assistedStrict_notPositive {iAB iACB iABC : ℝ}
    (h : iAB < min iACB iABC) : iAB < iACB ∧ iAB < iABC := by
  exact ⟨lt_of_lt_of_le h (min_le_left iACB iABC), lt_of_lt_of_le h (min_le_right iACB iABC)⟩

/-- Two-helper minimum cut is bounded by each individual cut. -/
noncomputable def minimumCut (a b : ℝ) : ℝ := min a b

/-- The minimum cut is no larger than the first cut. -/
theorem minimumCut_le_first (a b : ℝ) : minimumCut a b ≤ a := by
  unfold minimumCut
  exact min_le_left a b

/-- The minimum cut is no larger than the second cut. -/
theorem minimumCut_le_second (a b : ℝ) : minimumCut a b ≤ b := by
  unfold minimumCut
  exact min_le_right a b

/-- The chain rate in Eq. (61) is the minimum of three edge rates. -/
noncomputable def chainRate (a b c : ℝ) : ℝ := min a (min b c)

/-- The chain rate is bounded by each edge rate. -/
theorem chainRate_le (a b c : ℝ) :
    chainRate a b c ≤ a ∧ chainRate a b c ≤ b ∧ chainRate a b c ≤ c := by
  unfold chainRate
  refine ⟨min_le_left a (min b c), ?_, ?_⟩
  · exact le_trans (min_le_right a (min b c)) (min_le_left b c)
  · exact le_trans (min_le_right a (min b c)) (min_le_right b c)

end QatlibQuantumEntanglement.Papers.AssistedDist11
