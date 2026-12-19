module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-atom preparation probabilities and the alternate-`Ps` mismatch

ArXiv:0709.0802v1. The direct probability and the two incompatible printed `Ps` denominators
are evaluated separately. The literal arithmetic does not choose a physical repair.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.RobustAtoms07

/-- Normalization of the atom-cavity vacuum/excitation branches. -/
theorem emission_norm (x : ℝ) : (Real.cos x) ^ 2 + (Real.sin x) ^ 2 = 1 := by
  exact Real.cos_sq_add_sin_sq x

/-- Emission probability is nonnegative. -/
theorem emission_probability_nonneg (x : ℝ) : 0 ≤ (Real.sin x) ^ 2 := sq_nonneg _

/-- The two GHZ antibunching factors give the printed maximal probability. -/
theorem ghz_max_probability : (1 : ℝ) ^ 3 * (1 / 2) * (1 / 2) = 1 / 4 := by
  norm_num

/-- Direct-scheme probability before algebraic simplification. -/
noncomputable def directP (l r omega : ℝ) : ℝ :=
  (Real.sqrt 3 * l * r * omega / omega ^ 3) ^ 2 * (2 / 3)

/-- The direct probability simplifies to `2*l^2*r^2/omega^4`. -/
theorem directP_simplified {l r omega : ℝ} (h : omega ≠ 0) :
    directP l r omega = 2 * l ^ 2 * r ^ 2 / omega ^ 4 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold directP
  field_simp [h]
  ring_nf at hs ⊢
  rw [hs]
  ring

/-- Alternate-scheme bunching probability `Pt'`. -/
noncomputable def alternatePt (l r omega : ℝ) : ℝ :=
  omega ^ 4 / (2 * omega ^ 4 + 4 * l ^ 2 * r ^ 2)

/-- Preceding definition of `Ps` in the source. -/
noncomputable def printedPsDefinition (l r omega : ℝ) : ℝ :=
  omega ^ 4 / (2 * omega ^ 4 + 8 * l ^ 2 * r ^ 2)

/-- Different denominator substituted into the displayed `PW1` product. -/
noncomputable def printedPsSubstitution (l r omega : ℝ) : ℝ :=
  omega ^ 4 / (4 * omega ^ 4 + 8 * l ^ 2 * r ^ 2)

/-- At equal unit couplings and `Omega^2=2`, the direct probability is `1/2`. -/
theorem directP_equal {omega : ℝ} (h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    directP 1 1 omega = 1 / 2 := by
  rw [directP_simplified h]
  field_simp [h]
  nlinarith [hsq]

/-- The three equal-coupling probabilities have different exact values. -/
theorem alternate_probabilities_equal {omega : ℝ} (_h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    alternatePt 1 1 omega = 1 / 3 ∧
    printedPsDefinition 1 1 omega = 1 / 4 ∧
    printedPsSubstitution 1 1 omega = 1 / 6 := by
  have h4 : omega ^ 4 = 4 := by nlinarith [hsq]
  unfold alternatePt printedPsDefinition printedPsSubstitution
  norm_num [h4]

/-- The substituted product gives the printed `PW1=1/36`. -/
theorem pw1_printed {omega : ℝ} (h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    directP 1 1 omega * alternatePt 1 1 omega * printedPsSubstitution 1 1 omega = 1 / 36 := by
  rw [directP_equal h hsq]
  rcases alternate_probabilities_equal h hsq with ⟨ht, hs, hsub⟩
  rw [ht, hsub]
  norm_num

/-- The preceding `Ps` definition instead gives `PW1=1/24`. -/
theorem pw1_literal {omega : ℝ} (h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    directP 1 1 omega * alternatePt 1 1 omega * printedPsDefinition 1 1 omega = 1 / 24 := by
  rw [directP_equal h hsq]
  rcases alternate_probabilities_equal h hsq with ⟨ht, hs, hsub⟩
  rw [ht, hs]
  norm_num

/-- The two `Ps` forms cannot be identified at the equal-coupling example. -/
theorem printedPs_forms_differ {omega : ℝ} (h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    printedPsDefinition 1 1 omega ≠ printedPsSubstitution 1 1 omega := by
  rcases alternate_probabilities_equal h hsq with ⟨ht, hs, hsub⟩
  rw [hs, hsub]
  norm_num

/-- The fourfold totals are `1/9` under substitution and `1/6` under the preceding definition. -/
theorem fourfold_totals {omega : ℝ} (h : omega ≠ 0) (hsq : omega ^ 2 = 2) :
    4 * (directP 1 1 omega * alternatePt 1 1 omega * printedPsSubstitution 1 1 omega) = 1 / 9 ∧
    4 * (directP 1 1 omega * alternatePt 1 1 omega * printedPsDefinition 1 1 omega) = 1 / 6 := by
  constructor
  · rw [pw1_printed h hsq]; norm_num
  · rw [pw1_literal h hsq]; norm_num

/-- Fidelity of a normalized unequal two-branch GHZ state with the balanced GHZ state. -/
noncomputable def couplingFidelity (l r : ℝ) : ℝ := (l + r) ^ 2 / (2 * (l ^ 2 + r ^ 2))

/-- At ratio `1.1`, the fidelity is exactly `441/442`, hence above `.98`. -/
theorem coupling_fidelity_1_1 :
    couplingFidelity (11 / 10) 1 = 441 / 442 ∧ (98 / 100 : ℝ) < couplingFidelity (11 / 10) 1 := by
  constructor <;> norm_num [couplingFidelity]

/-- The three direct-W branches are normalized. -/
theorem w_branch_normalization : 3 * (1 / 3 : ℝ) = 1 := by
  norm_num

end QatlibQuantumEntanglement.Papers.RobustAtoms07
