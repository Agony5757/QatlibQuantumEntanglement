module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Refinement of finite contextual fraction programs

The finite histogram and coarse-graining argument in arXiv:2601.07686v1,
§III.A, Eq. (7) and the contextual fraction monotonicity statement.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvBellCtx26

variable {A B C H : Type*} [Fintype A]

/-- Sum the weights in the fibers of a finite binning map. -/
def push [DecidableEq B] (f : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if f a = b then p a else 0

/-- Binning preserves total mass, for signed or unsigned tables. -/
theorem push_mass [Fintype B] [DecidableEq B] (f : A → B) (p : A → ℝ) :
    (∑ b, push f p b) = ∑ a, p a := by
  rw [show (∑ b, push f p b) = ∑ a, ∑ b, if f a = b then p a else 0 from Finset.sum_comm]
  simp [eq_comm]

/-- Coarse binning after fine binning is the pushforward for the
composite map. -/
theorem push_comp [Fintype B] [DecidableEq B] [DecidableEq C] (f : A → B) (g : B → C) (p : A → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  funext c
  unfold push
  calc
    (∑ b, if g b = c then ∑ a, if f a = b then p a else 0 else 0) =
        ∑ b, ∑ a, if f a = b then (if g b = c then p a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = ∑ a, ∑ b, if f a = b then (if g b = c then p a else 0) else 0 := Finset.sum_comm
    _ = _ := by simp [Function.comp_apply, eq_comm]

/-- Pointwise domination of tables is preserved by binning. -/
theorem push_mono [DecidableEq B] (f : A → B) {p q : A → ℝ} (hpq : p ≤ q) :
    push f p ≤ push f q := by
  intro b
  exact Finset.sum_le_sum fun a _ => by split <;> simp_all only [Pi.le_def, le_rfl]

/-- A nonnegative global sub-probability assigns at most the observed
mass to each local outcome in each context. -/
def feasible [DecidableEq B] (restrict : H → A → B) (observed : H → B → ℝ)
    (global : A → ℝ) : Prop :=
  (∀ a, 0 ≤ global a) ∧ ∀ h, push (restrict h) global ≤ observed h

/-- Every fine feasible global table pushes down to a coarse feasible
table of the same mass. This is the feasible-set comparison for the
finite contextual fraction hierarchy. -/
theorem feasible_coarsen {G : Type*} [Fintype G] [Fintype B] [DecidableEq B] [DecidableEq C] [DecidableEq G]
    (fine : H → A → B) (coarse : H → G → C)
    (globalBin : A → G) (bins : H → B → C)
    (hcomm : ∀ h, coarse h ∘ globalBin = bins h ∘ fine h)
    (observed : H → B → ℝ) (global : A → ℝ) (hf : feasible fine observed global) :
    feasible coarse (fun h => push (bins h) (observed h)) (push globalBin global) ∧
      (∑ g, push globalBin global g) = ∑ a, global a := by
  refine ⟨⟨?_, ?_⟩, push_mass _ _⟩
  · intro g
    exact Finset.sum_nonneg fun a _ => by split <;> simp_all only [le_rfl, hf.1]
  · intro h
    rw [push_comp, hcomm, ← push_comp]
    exact push_mono _ (hf.2 h)

/-- The set of candidate noncontextual masses at fine resolution embeds
in the corresponding coarse feasible masses. -/
theorem feasible_mass_subset {G : Type*} [Fintype G] [Fintype B] [DecidableEq B] [DecidableEq C] [DecidableEq G]
    (fine : H → A → B) (coarse : H → G → C)
    (globalBin : A → G) (bins : H → B → C)
    (hcomm : ∀ h, coarse h ∘ globalBin = bins h ∘ fine h)
    (observed : H → B → ℝ) :
    {m : ℝ | ∃ global, feasible fine observed global ∧ (∑ a, global a) = m} ⊆
      {m : ℝ | ∃ global, feasible coarse (fun h => push (bins h) (observed h)) global ∧
        (∑ g, global g) = m} := by
  rintro m ⟨global, hf, hm⟩
  obtain ⟨hc, hmass⟩ := feasible_coarsen fine coarse globalBin bins hcomm observed global hf
  exact ⟨push globalBin global, hc, hmass.trans hm⟩

end QatlibQuantumEntanglement.Papers.CvBellCtx26
