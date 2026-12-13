module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic

/-!
# Conditional strategy weights in the network witness

Hayes-Shuptar, Bhatti, Sainz and Elkouss, arXiv:2512.21962v1,
Eqs. (12)–(21), for a finite deterministic strategy set.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LinearNetwork25

open Finset

variable {A L : Type*} [DecidableEq A]
variable (outcome : L → A) (sourceWeight : L → ℝ)

/-- The observed weight is the pushforward of the deterministic strategies. -/
noncomputable def observed (strategies : Finset L) (a : A) : ℝ :=
  ∑ l ∈ strategies, if outcome l = a then sourceWeight l else 0

/-- Restriction of the joint strategy and outcome table to the selected columns. -/
noncomputable def conditioned (strategies : Finset L) (allowed : Finset A) (a : A) (l : L) : ℝ :=
  (if outcome l = a then sourceWeight l else 0) /
    ∑ b ∈ allowed, observed outcome sourceWeight strategies b

/-- In the selected outcomes, filtering strategies by their images preserves
the observed marginal up to the common conditioning factor. -/
theorem outcome_marginal (strategies : Finset L) (allowed : Finset A) {a : A}
    (ha : a ∈ allowed) :
    (∑ l ∈ strategies.filter (fun l => outcome l ∈ allowed),
      conditioned outcome sourceWeight strategies allowed a l) =
    observed outcome sourceWeight strategies a /
      (∑ b ∈ allowed, observed outcome sourceWeight strategies b) := by
  unfold conditioned observed
  rw [← Finset.sum_div, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : outcome l = a
  · simp [h, ha]
  · simp [h]

/-- A selected deterministic strategy has exactly its normalized prior as
its strategy marginal. -/
theorem strategy_marginal (strategies : Finset L) (allowed : Finset A) {l : L}
    (hl : outcome l ∈ allowed) :
    (∑ a ∈ allowed, conditioned outcome sourceWeight strategies allowed a l) =
    sourceWeight l / (∑ a ∈ allowed, observed outcome sourceWeight strategies a) := by
  unfold conditioned
  rw [← Finset.sum_div]
  congr 1
  simp [eq_comm, hl]

/-- If the selected mass is positive, the conditional table sums to one. -/
theorem conditioned_normalized (strategies : Finset L) (allowed : Finset A)
    (h : 0 < ∑ b ∈ allowed, observed outcome sourceWeight strategies b) :
    (∑ a ∈ allowed, ∑ l ∈ strategies.filter (fun l => outcome l ∈ allowed),
       conditioned outcome sourceWeight strategies allowed a l) = 1 := by
  rw [Finset.sum_congr rfl
    (fun _ ha => outcome_marginal outcome sourceWeight strategies allowed ha)]
  rw [← Finset.sum_div, div_self h.ne']

end QatlibQuantumEntanglement.Papers.LinearNetwork25
