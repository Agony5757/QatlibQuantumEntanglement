module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic and vector forms of the parity-CHSH upper bound

ArXiv:2504.13427v1, Eq. (1) and the grouped correlators.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ParityChsh25

/-- True denotes the negative dichotomic outcome. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

/-- The deterministic value of the parity-CHSH functional. -/
noncomputable def localValue (a₀ a₁ b₀ b₁ c : Bool) : ℝ :=
  (sign a₀ * (sign b₀ + sign b₁) + sign a₁ * (sign b₀-sign b₁) * sign c)/2

/-- Each deterministic assignment has absolute value exactly one. -/
theorem local_abs (a₀ a₁ b₀ b₁ c : Bool) : |localValue a₀ a₁ b₀ b₁ c| = 1 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases c <;> norm_num [localValue,sign]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The grouped vector expression with the spectator's sign composed
into Alice's second effective vector. -/
noncomputable def vectorValue (a₀ a₁ b₀ b₁ : E) : ℝ :=
  (inner ℝ a₀ (b₀+b₁) + inner ℝ a₁ (b₀-b₁))/2

/-- Norm-one measurement vectors give the complete √2 upper bound
for this grouped vector model. -/
theorem vector_abs_le (a₀ a₁ b₀ b₁ : E)
    (ha₀ : ‖a₀‖ ≤ 1) (ha₁ : ‖a₁‖ ≤ 1) (hb₀ : ‖b₀‖ ≤ 1) (hb₁ : ‖b₁‖ ≤ 1) :
    |vectorValue a₀ a₁ b₀ b₁| ≤ Real.sqrt 2 := by
  have h := CausalChsh25.vector_tsirelson_bound a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  unfold vectorValue
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

end QatlibQuantumEntanglement.Papers.ParityChsh25
