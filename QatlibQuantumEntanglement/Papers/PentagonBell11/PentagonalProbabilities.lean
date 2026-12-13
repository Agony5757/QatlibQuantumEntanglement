module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pentagonal Bell probability expressions

The three local tables and the CHSH identity of arXiv:1106.4754v2,
Eqs. (2)–(4) and §VI.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PentagonBell11

/-- The sign assigned to a Boolean outcome. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The normalized binary probability expansion in §VI, written
with explicit local means and two-site correlators. -/
noncomputable def probability (A B : Bool → ℝ) (E : Bool → Bool → ℝ) (x y a b : Bool) : ℝ :=
  (1 + sign a * A x + sign b * B y + sign a * sign b * E x y) / 4

/-- The four joint events common to the three source inequalities. -/
def fourEvents (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  p false false false false + p false true true true +
    p true true true false + p true false false false

/-- The second pentagonal Bell expression includes Bob's marginal
for outcome one at setting zero. -/
noncomputable def secondValue (A B : Bool → ℝ) (E : Bool → Bool → ℝ) : ℝ :=
  fourEvents (probability A B E) + (1 - B false) / 2

/-- For the second inequality, the actual event sum is the shifted
and rescaled CHSH expression printed in §VI. -/
theorem secondValue_eq_chsh (A B : Bool → ℝ) (E : Bool → Bool → ℝ) :
    secondValue A B E =
      3 / 2 + (E false false + E false true + E true false - E true true) / 4 := by
  simp only [secondValue, fourEvents, probability, sign, ite_true, ite_false,
    Bool.false_eq_true]
  ring

/-- The point probability of an event under a deterministic local strategy. -/
def vertex (a b : Bool → Bool) (x y s t : Bool) : ℝ :=
  (if a x = s then 1 else 0) * (if b y = t then 1 else 0)

/-- The five events of the first table can score at most two on any
deterministic local strategy. -/
theorem first_deterministic_bound (a b : Bool → Bool) :
    fourEvents (vertex a b) + vertex a b false false true true ≤ 2 := by
  cases ha0 : a false <;> cases ha1 : a true <;> cases hb0 : b false <;> cases hb1 : b true <;>
    norm_num [fourEvents, vertex, ha0, ha1, hb0, hb1]

/-- The marginal version also obeys the local deterministic bound two. -/
theorem second_deterministic_bound (a b : Bool → Bool) :
    fourEvents (vertex a b) + (if b false then 1 else 0) ≤ 2 := by
  cases ha0 : a false <;> cases ha1 : a true <;> cases hb0 : b false <;> cases hb1 : b true <;>
    norm_num [fourEvents, vertex, ha0, ha1, hb0, hb1]

/-- Real unit-ball vector correlators give the source quantum upper
bound for the second inequality. -/
theorem second_vector_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B : Bool → ℝ) (u v : Bool → V) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    secondValue A B (fun x y => inner ℝ (u x) (v y)) ≤ (3 + Real.sqrt 2) / 2 := by
  rw [secondValue_eq_chsh]
  have h := (le_abs_self _).trans
    (CausalChsh25.vector_tsirelson_bound (u false) (u true) (v false) (v true)
      (hu false) (hu true) (hv false) (hv true))
  rw [inner_add_right, inner_sub_right] at h
  linarith

end QatlibQuantumEntanglement.Papers.PentagonBell11
