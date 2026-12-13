module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The four adaptive CHSH variants

ArXiv:2003.00349v5, the game table in the section on quantum theory
in the adaptive CHSH game.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TheorySelf20

/-- The right-hand parity requirement for each of the four choices. -/
def targetParity (version : Fin 4) (x z : Bool) : Bool :=
  ![(!x && z), !(!x && !z), (!x && !z), !(!x && z)] version

/-- The winning question count for a fixed pair of deterministic endpoints. -/
def wins (version : Fin 4) (A C : Bool → Bool) : ℕ :=
  ∑ x, ∑ z, if (A x ^^ C z) = targetParity version x z then 1 else 0

/-- None of the four source variants allows all four questions to win
with deterministic endpoint answers. -/
theorem wins_le (version : Fin 4) (A C : Bool → Bool) : wins version A C ≤ 3 := by
  simp only [wins, Fintype.sum_bool]
  fin_cases version <;>
    cases ha₀ : A false <;> cases ha₁ : A true <;>
    cases hc₀ : C false <;> cases hc₁ : C true <;>
    norm_num [targetParity, ha₀, ha₁, hc₀, hc₁]

/-- Each variant has a deterministic strategy attaining three wins. -/
theorem wins_attains (version : Fin 4) : ∃ A C : Bool → Bool, wins version A C = 3 := by
  fin_cases version
  · exact ⟨fun _ => false, fun _ => false, by decide⟩
  · exact ⟨fun _ => true, fun _ => false, by decide⟩
  · exact ⟨fun _ => false, fun _ => false, by decide⟩
  · exact ⟨fun _ => true, fun _ => false, by decide⟩

/-- A finite local mixture may adapt its choice to the common label.
Its normalized question success is at most three quarters. -/
theorem mixtures_le {L : Type*} [Fintype L] (p : L → ℝ) (version : L → Fin 4)
    (A C : L → Bool → Bool) (hp : ∀ l, 0 ≤ p l) (hn : ∑ l, p l = 1) :
    (∑ l, p l * ((wins (version l) (A l) (C l) : ℝ) / 4)) ≤ 3 / 4 := by
  calc
    _ ≤ ∑ l, p l * (3 / 4 : ℝ) := Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast wins_le (version l) (A l) (C l))
          (by norm_num)) (hp l)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

end QatlibQuantumEntanglement.Papers.TheorySelf20
