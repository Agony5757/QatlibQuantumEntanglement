module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-player minority payoffs and the parity moment

ArXiv:0803.0579v2, Eqs. (5)–(7), in the measured outcome basis.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MinorityBell08

/-- The number of measured ones in a four-player profile. -/
def ones (b : Fin 4 → Bool) : ℕ := ∑ i, if b i then 1 else 0

/-- Exactly one player wins when the count is one or three, and the
total payoff is averaged over four players. -/
noncomputable def payoff (b : Fin 4 → Bool) : ℝ :=
  if ones b = 1 ∨ ones b = 3 then 1/4 else 0

/-- The four-output signed parity. -/
def parity (b : Fin 4 → Bool) : ℝ := ∏ i, if b i then -1 else 1

private theorem payoff_four (b₀ b₁ b₂ b₃ : Bool) :
    payoff ![b₀,b₁,b₂,b₃] = (1-parity ![b₀,b₁,b₂,b₃])/8 := by
  unfold payoff ones parity
  simp only [Fin.sum_univ_four, Fin.prod_univ_succ]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

/-- The payoff observable is the parity deficit divided by eight on
each of the sixteen classical outcome profiles. -/
theorem payoff_eq_parity (b : Fin 4 → Bool) :
    payoff b = (1-parity b)/8 := by
  have he : ![b 0,b 1,b 2,b 3] = b := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using payoff_four (b 0) (b 1) (b 2) (b 3)

/-- The expected average payoff is determined exactly by the parity
expectation on a finite normalized distribution. -/
theorem expected_payoff {H : Type*} [Fintype H] (w : H → ℝ) (b : H → Fin 4 → Bool)
    (hn : ∑ h, w h = 1) :
    ∑ h, w h * payoff (b h) = (1-∑ h, w h * parity (b h))/8 := by
  calc
    (∑ h, w h * payoff (b h)) = (∑ h, w h * (1-parity (b h)))/8 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      rw [payoff_eq_parity]
      ring
    _ = _ := by simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn]

end QatlibQuantumEntanglement.Papers.MinorityBell08
