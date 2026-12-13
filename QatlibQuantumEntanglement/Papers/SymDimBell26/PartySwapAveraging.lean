module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Symmetric Bell functionals and averaging the two party orders

Hsu et al., arXiv:2601.02893v4, Eqs. (9)–(12) and (19).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymDimBell26

variable {I : Type*} [Fintype I]

/-- A table index combines the setting and outcome at a site. -/
abbrev Table (I : Type*) := I × I → ℝ

/-- Exchange the parties in a finite correlation table. -/
def swap (p : Table I) : Table I := fun i => p i.swap

/-- The equal mixture of each party order, as in Eq. (12). -/
noncomputable def symmetrize (p : Table I) : Table I := fun i => (p i + swap p i) / 2

/-- The Bell functional evaluated on a finite table. -/
def value (β p : Table I) : ℝ := ∑ i, β i * p i

omit [Fintype I] in
/-- The symmetrized table is invariant under exchanging parties. -/
theorem swap_symmetrize (p : Table I) : swap (symmetrize p) = symmetrize p := by
  funext i
  rcases i with ⟨x, y⟩
  change (p (y, x) + p (x, y)) / 2 = (p (x, y) + p (y, x)) / 2
  ring

/-- Simultaneously exchanging the table and its coefficients preserves
their Bell pairing. -/
theorem value_swap (β p : Table I) : value (swap β) (swap p) = value β p := by
  unfold value swap
  exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ (fun _ => rfl)

/-- Symmetric coefficients give the same value before and after averaging
over the two party orders. -/
theorem value_symmetrize (β p : Table I) (hβ : swap β = β) :
    value β (symmetrize p) = value β p := by
  have hs : value β (swap p) = value β p := by simpa only [hβ] using value_swap β p
  calc
    value β (symmetrize p) = (value β p + value β (swap p)) / 2 := by
      unfold value symmetrize
      simp only [div_eq_mul_inv, ← Finset.sum_add_distrib]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hs]; ring

/-- Any feasible set closed under swapping and equal mixing has
a symmetric maximizer whenever the original maximizer exists. -/
theorem symmetric_maximizer (β p : Table I) (Q : Set (Table I)) (hβ : swap β = β)
    (hp : p ∈ Q) (hmax : ∀ q ∈ Q, value β q ≤ value β p)
    (hswap : ∀ q ∈ Q, swap q ∈ Q)
    (hmix : ∀ q ∈ Q, ∀ r ∈ Q, (fun i => (q i + r i) / 2) ∈ Q) :
    ∃ q ∈ Q, swap q = q ∧ ∀ r ∈ Q, value β r ≤ value β q := by
  refine ⟨symmetrize p, hmix p hp (swap p) (hswap p hp), swap_symmetrize p, ?_⟩
  intro r hr
  rw [value_symmetrize β p hβ]
  exact hmax r hr

/-- The two orthogonal flag values in the source construction can be
indexed by a Boolean factor, which doubles the dimension exactly. -/
theorem flagged_dimension : Fintype.card (I × Bool) = 2 * Fintype.card I := by
  simp [Fintype.card_prod, mul_comm]

end QatlibQuantumEntanglement.Papers.SymDimBell26
