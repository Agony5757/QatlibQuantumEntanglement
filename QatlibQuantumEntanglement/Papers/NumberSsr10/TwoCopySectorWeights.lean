module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-copy particle-number sectors and the weighted Bell score

Heaney et al., arXiv:1006.2759v2, the single-particle example in §IV.A
and the superselection discussion in §V.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NumberSsr10

/-- The left occupation of the two single-particle copies is 0, 1 or 2. -/
def occupation (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 1 else 0)

/-- For independent balanced delocalized copies, each occupation label
pair has weight 1/4 in the number basis. -/
noncomputable def sectorWeight (n : ℕ) : ℝ :=
  (if occupation false false = n then 1/4 else 0) +
  (if occupation false true = n then 1/4 else 0) +
  (if occupation true false = n then 1/4 else 0) +
  (if occupation true true = n then 1/4 else 0)

/-- The weights are 1/4, 1/2 and 1/4 in their natural sector order. -/
theorem sector_weights :
    sectorWeight 0 = 1/4 ∧ sectorWeight 1 = 1/2 ∧ sectorWeight 2 = 1/4 := by
  norm_num [sectorWeight,occupation]

/-- A number-block diagonal Bell observable averages its three sector
values with these projected-state weights. -/
noncomputable def sectorScore (b₀ b₁ b₂ : ℝ) : ℝ :=
  sectorWeight 0*b₀ + sectorWeight 1*b₁ + sectorWeight 2*b₂

/-- Classical edge sectors and a Tsirelson-bounded middle sector limit
the finite sector score to the reported value 1+√2. -/
theorem sector_score_le (b₀ b₁ b₂ : ℝ)
    (h₀ : b₀ ≤ 2) (h₁ : b₁ ≤ 2*Real.sqrt 2) (h₂ : b₂ ≤ 2) :
    sectorScore b₀ b₁ b₂ ≤ 1+Real.sqrt 2 := by
  rcases sector_weights with ⟨w₀,w₁,w₂⟩
  unfold sectorScore
  rw [w₀,w₁,w₂]
  linarith

/-- Saturation of each block reaches the exact reported two-copy value. -/
theorem sector_score_attained :
    sectorScore 2 (2*Real.sqrt 2) 2 = 1+Real.sqrt 2 := by
  rcases sector_weights with ⟨w₀,w₁,w₂⟩
  unfold sectorScore
  rw [w₀,w₁,w₂]
  ring

end QatlibQuantumEntanglement.Papers.NumberSsr10
