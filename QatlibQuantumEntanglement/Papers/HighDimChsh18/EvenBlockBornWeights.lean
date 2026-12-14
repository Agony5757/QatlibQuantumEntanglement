module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even-dimensional computational reference block weights

ArXiv:1803.05904v2, Lemma 1, the paired computational-basis block probabilities
of the ideal maximally entangled reference state in even local dimension `2 * k`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HighDimChsh18

/-- Computational-basis Born weight of the maximally entangled state in even
local dimension `2 * k`. -/
noncomputable def compBornWeight (k : ℕ) (a b : Fin (2 * k)) : ℝ :=
  if a = b then (1 : ℝ) / (2 * k : ℝ) else 0

/-- Sum of computational-basis Born weights inside the `m`-th `2 × 2` block
`{2m, 2m + 1} × {2m, 2m + 1}`. -/
noncomputable def blockWeight (k : ℕ) (m : Fin k) : ℝ :=
  let i0 : Fin (2 * k) := ⟨2 * m.1, by omega⟩
  let i1 : Fin (2 * k) := ⟨2 * m.1 + 1, by omega⟩
  compBornWeight k i0 i0 + compBornWeight k i0 i1 +
    compBornWeight k i1 i0 + compBornWeight k i1 i1

/-- Off-block computational-basis outcomes carry zero Born weight. -/
theorem cross_weight_zero (k : ℕ) (a b : Fin (2 * k)) (h : a.1 / 2 ≠ b.1 / 2) :
    compBornWeight k a b = 0 := by
  have hab : a ≠ b := by
    intro heq
    exact h (congrArg (fun x : Fin (2 * k) => x.1 / 2) heq)
  simp [compBornWeight, hab]

/-- Each paired computational block `{2m, 2m + 1} × {2m, 2m + 1}` has exact
Born weight `1 / k`. -/
theorem block_weight_eq (k : ℕ) (hk : k ≠ 0) (m : Fin k) :
    blockWeight k m = (1 : ℝ) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hne : (⟨2 * m.1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * m.1 + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  simp only [blockWeight, compBornWeight, ↓reduceIte, hne, hne.symm]
  field_simp
  ring

/-- The `k` paired computational block weights sum to `1`. -/
theorem total_block_weight_eq_one (k : ℕ) (hk : k ≠ 0) :
    (∑ m : Fin k, blockWeight k m) = 1 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp [block_weight_eq k hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hkR]

end QatlibQuantumEntanglement.Papers.HighDimChsh18
