module

public import QatlibQuantumEntanglement.Papers.LogicalBell12.WeightedLogicalBound
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The finite Mermin score and bounds on perfect postselected agreement

La Cour, arXiv:2104.14503v1, Eqs. (10)–(11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GhzLocal21

open QatlibQuantumEntanglement.Papers.LogicalBell12

/-- True denotes a local outcome of minus one. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The four parity outcomes for the settings XYZ, XY′Z′, X′YZ′, X′Y′Z. -/
def parity (a b c : Bool → Bool) : Fin 4 → Bool :=
  ![a false ^^ b false ^^ c false, a false ^^ b true ^^ c true,
    a true ^^ b false ^^ c true, a true ^^ b true ^^ c false]

/-- The deterministic version of the source's Eq. (11). -/
def score (a b c : Bool → Bool) : ℝ :=
  sign (parity a b c 0) - sign (parity a b c 1) -
    sign (parity a b c 2) - sign (parity a b c 3)

private theorem deterministic (a₀ a₁ b₀ b₁ c₀ c₁ : Bool) :
    |score (fun i => if i then a₁ else a₀) (fun i => if i then b₁ else b₀)
      (fun i => if i then c₁ else c₀)| = 2 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;>
    norm_num [score, parity, sign]

/-- Every deterministic assignment has absolute Mermin score two. -/
theorem score_abs_eq_two (a b c : Bool → Bool) : |score a b c| = 2 := by
  have expand (f : Bool → Bool) : (fun i => if i then f true else f false) = f := by
    funext i
    cases i <;> rfl
  simpa only [expand] using deterministic (a false) (a true) (b false) (b true) (c false) (c true)

/-- The ideal GHZ sign pattern in the paper's convention. -/
def ideal (i : Fin 4) : Bool := i != 0

/-- At least one of the four ideal product signs disagrees with every
deterministic local outcome table. -/
theorem some_failed_setting (a b c : Bool → Bool) :
    ∃ i, parity a b c i ≠ ideal i := by
  by_contra! h
  have hscore := score_abs_eq_two a b c
  simp only [score, h] at hscore
  norm_num [ideal, sign] at hscore

/-- If a setting's finite detected sample agrees perfectly with the ideal
parity, the sum of its four unconditioned detection rates is at most three. -/
theorem perfect_detection_sum_le_three {H : Type*} [Fintype H]
    (q : H → ℝ) (a b c : H → Bool → Bool) (detect : H → Fin 4 → Bool)
    (hq : ∀ h, 0 ≤ q h) (hn : ∑ h, q h = 1)
    (hcorrect : ∀ h i, detect h i = true → parity (a h) (b h) (c h) i = ideal i) :
    ∑ i, probability q (fun h => detect h i) ≤ 3 := by
  have hfail (h : H) : ∃ i, detect h i = false := by
    obtain ⟨i, hi⟩ := some_failed_setting (a h) (b h) (c h)
    refine ⟨i, ?_⟩
    cases hd : detect h i
    · rfl
    · exact False.elim (hi (hcorrect h i hd))
  have hb := inconsistent_bound q detect hq hn hfail
  norm_num at hb
  exact hb

/-- At least one of the perfect postselected setting samples has
unconditioned detection probability at most three quarters. -/
theorem perfect_detection_some_le {H : Type*} [Fintype H]
    (q : H → ℝ) (a b c : H → Bool → Bool) (detect : H → Fin 4 → Bool)
    (hq : ∀ h, 0 ≤ q h) (hn : ∑ h, q h = 1)
    (hcorrect : ∀ h i, detect h i = true → parity (a h) (b h) (c h) i = ideal i) :
    ∃ i, probability q (fun h => detect h i) ≤ 3 / 4 := by
  by_contra! h
  have hs := perfect_detection_sum_le_three q a b c detect hq hn hcorrect
  rw [Fin.sum_univ_four] at hs
  linarith [h 0, h 1, h 2, h 3]

end QatlibQuantumEntanglement.Papers.GhzLocal21
