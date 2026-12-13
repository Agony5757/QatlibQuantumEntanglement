module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic

/-!
# The additive communication restriction of a Bell score

Tavakoli et al., arXiv:1907.01322v3, Eqs. (5)–(8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CommBell19

variable {M : Type*} [AddCommGroup M]

/-- An additive communication task hides the Bell term under a
common input offset. -/
def guess (a b offset : M) : M := (a+offset)+b

/-- Exact event correspondence holds for every offset, over an arbitrary
additive outcome group. -/
theorem guess_matches (a b offset target : M) :
    guess a b offset = offset+target ↔ a+b=target := by
  rw [guess, add_right_comm a offset b, add_comm (a+b) offset, add_left_cancel_iff]

/-- A finite score built from rewarded and penalized target events
agrees with its additive communication version. -/
theorem score_eq {H : Type*} [Fintype H] (w : H → ℝ) (a b offset right wrong : H → M)
    [DecidableEq M] :
    (∑ h, w h * ((if guess (a h) (b h) (offset h) = offset h+right h then 1 else 0) -
      (if guess (a h) (b h) (offset h) = offset h+wrong h then 1 else 0))) =
    ∑ h, w h * ((if a h+b h=right h then 1 else 0) - (if a h+b h=wrong h then 1 else 0)) := by
  simp only [guess_matches]

end QatlibQuantumEntanglement.Papers.CommBell19
