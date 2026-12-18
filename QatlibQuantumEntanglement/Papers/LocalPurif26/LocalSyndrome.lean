module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Localized syndrome acceptance and channel-use recurrence

ArXiv:2604.02428v1, Eqs. (17)–(19) and Appendix A.
Only Boolean error labels and deterministic resource arithmetic are formalized.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LocalPurif26

/-- Whether the auxiliary target syndrome agrees with the main target syndrome. -/
def acceptTarget (muT nuT : Bool) : Bool := muT == nuT

/-- Identical target syndromes pass localized postselection. -/
theorem acceptTarget_self (muT : Bool) : acceptTarget muT muT = true := by
  cases muT <;> rfl

/-- Opposite target syndromes fail localized postselection. -/
theorem acceptTarget_ne (muT : Bool) : acceptTarget muT (!muT) = false := by
  cases muT <;> rfl

/-- The accepted auxiliary target label is determined by the main label. -/
theorem accepted_nu_eq {muT nuT : Bool} (h : acceptTarget muT nuT = true) : nuT = muT := by
  cases muT <;> cases nuT <;> simp_all [acceptTarget]

/-- Next expected LEP channel use from the previous cost, auxiliary edges and success probability. -/
noncomputable def lepNext (R M p : ℝ) : ℝ := (R + M) / p

/-- Unit success probability reduces the LEP recurrence to adding the auxiliary edge cost. -/
theorem lepNext_one (R M : ℝ) : lepNext R M 1 = R + M := by
  norm_num [lepNext]

/-- A positive auxiliary cost makes the next expected resource strictly larger when p≤1. -/
theorem lepNext_gt {R M p : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hp : 0 < p) (hp1 : p ≤ 1) :
    R < lepNext R M p := by
  have hnonneg : 0 ≤ R + M := by linarith
  have hle : R + M ≤ lepNext R M p := by
    unfold lepNext
    exact (le_div_iff₀ hp).mpr (by nlinarith)
  unfold lepNext at hle ⊢
  have hgt : R < R + M := by linarith
  exact lt_of_lt_of_le hgt hle

/-- LEP expected resources are nonnegative for nonnegative costs and positive success probability. -/
theorem lepNext_nonneg {R M p : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hp : 0 < p) :
    0 ≤ lepNext R M p := by
  unfold lepNext
  positivity


end QatlibQuantumEntanglement.Papers.LocalPurif26
