module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The symmetric measurement-dependent CHSH model

The four losing-setting distributions in arXiv:2007.11903v1,
Eqs. (24), (27)–(30) and Table I.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MeasureDep20

/-- The hidden label specifies the one input pair where a local
parity strategy loses. -/
abbrev Setting := Bool × Bool

/-- The desired parity, with the one designated loss flipped. -/
def parity (lose : Setting) (x y : Bool) : Bool :=
  (x && y) ^^ decide ((x,y) = lose)

/-- Alice implements the first column of the parity table. -/
def alice (lose : Setting) (x : Bool) : Bool := parity lose x false

/-- Bob implements the difference between the two first-row parities. -/
def bob (lose : Setting) (y : Bool) : Bool := parity lose false y ^^ parity lose false false

/-- Each four-entry parity table factors into the two local response
functions and differs from CHSH precisely at its designated setting. -/
theorem local_parity (lose : Setting) (x y : Bool) :
    (alice lose x ^^ bob lose y) = parity lose x y := by
  rcases lose with ⟨l,r⟩
  cases l <;> cases r <;> cases x <;> cases y <;> decide

/-- Both directions of conditioning use this symmetric matrix when
the hidden labels and setting pairs are uniform. -/
noncomputable def conditional (p : ℝ) (s lose : Setting) : ℝ :=
  if s = lose then p else (1 - p) / 3

/-- The table has nonnegative entries throughout the physical probability range. -/
theorem conditional_nonneg (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (s lose : Setting) :
    0 ≤ conditional p s lose := by
  unfold conditional
  split <;> linarith

/-- For each supplied setting, the four conditional hidden weights
sum to one. The columns have the same normalization by symmetry. -/
theorem conditional_rows (p : ℝ) (s : Setting) : ∑ lose, conditional p s lose = 1 := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> simp [Fintype.sum_prod_type, conditional, Prod.mk.injEq] <;> ring

/-- Starting with uniformly distributed hidden labels yields the
uniform marginal on the setting pairs. -/
theorem setting_marginal (p : ℝ) (s : Setting) :
    (∑ lose, (1 / 4 : ℝ) * conditional p s lose) = 1 / 4 := by
  rw [← Finset.mul_sum, conditional_rows, mul_one]

/-- For a fixed input, the local responses under the conditional
distribution win with probability exactly one minus p. -/
theorem win_probability (p : ℝ) (x y : Bool) :
    (∑ lose, if (alice lose x ^^ bob lose y) = (x && y) then conditional p (x,y) lose else 0) =
      1 - p := by
  have heq : (∑ lose, if (alice lose x ^^ bob lose y) = (x && y) then conditional p (x,y) lose else 0) =
      ∑ lose, if parity lose x y = (x && y) then conditional p (x,y) lose else 0 := by
    apply Finset.sum_congr rfl
    intro lose _
    rw [local_parity]
  rw [heq]
  cases x <;> cases y <;>
    norm_num [parity, conditional, Fintype.sum_prod_type, Prod.mk.injEq] <;> ring

/-- The signed CHSH score obtained by averaging the uniformly
sampled conditional win tables. -/
noncomputable def chshScore (p : ℝ) : ℝ :=
  4 * (2 * (∑ s : Setting, (1 / 4 : ℝ) *
    (∑ lose, if (alice lose s.1 ^^ bob lose s.2) = (s.1 && s.2) then conditional p s lose else 0)) - 1)

/-- The symmetric setting-dependent model reaches Eq. (24). -/
theorem chshScore_eq (p : ℝ) : chshScore p = 4 - 8 * p := by
  unfold chshScore
  have h (s : Setting) :
      (∑ lose, if (alice lose s.1 ^^ bob lose s.2) = (s.1 && s.2) then conditional p s lose else 0) = 1 - p :=
    win_probability p s.1 s.2
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  ring

/-- Binary logarithm in the units of the source's mutual information. -/
noncomputable def log₂ (p : ℝ) : ℝ := Real.log p / Real.log 2

/-- The information in a posterior row relative to a uniform row. -/
noncomputable def rowInfo (p : ℝ) (s : Setting) : ℝ :=
  2 + ∑ lose, conditional p s lose * log₂ (conditional p s lose)

/-- Every row has the information cost in Eqs. (29)–(30), with the
parameter before substituting the target CHSH score. -/
theorem rowInfo_eq (p : ℝ) (hp : p < 1) (s : Setting) :
    rowInfo p s = 2 + p * log₂ p + (1 - p) * log₂ (1 - p) - (1 - p) * log₂ 3 := by
  have hlog : log₂ ((1 - p) / 3) = log₂ (1 - p) - log₂ 3 := by
    unfold log₂
    rw [Real.log_div (ne_of_gt (sub_pos.mpr hp)) (by norm_num)]
    ring
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;>
    simp [rowInfo, Fintype.sum_prod_type, conditional, Prod.mk.injEq, hlog] <;> ring

end QatlibQuantumEntanglement.Papers.MeasureDep20
