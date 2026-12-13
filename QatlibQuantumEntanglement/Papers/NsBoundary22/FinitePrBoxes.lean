module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# The binary Popescu–Rohrlich probability tables

ArXiv:2207.13850v3, §2.1, Eqs. (2)–(3), and §2.5, Eq. (16).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NsBoundary22

/-- Required output parity for one of the eight PR vertices. -/
def target (α β γ x y : Bool) : Bool :=
  (((x && y) ^^ (α && x)) ^^ (β && y)) ^^ γ

/-- A probability entry of the PR table. -/
noncomputable def probability (α β γ x y a b : Bool) : ℝ :=
  if (a ^^ b) = target α β γ x y then 1 / 2 else 0

/-- All eight PR tables have uniform Alice and Bob marginal probabilities. -/
theorem uniform_margins (α β γ x y a b : Bool) :
    (∑ b', probability α β γ x y a b') = 1 / 2 ∧
      (∑ a', probability α β γ x y a' b) = 1 / 2 := by
  cases h : target α β γ x y <;> cases a <;> cases b <;>
    norm_num [probability, Fintype.sum_bool, h]

/-- Each probability table is nonnegative and normalized for every
input pair. The preceding uniform marginals certify nonsignaling. -/
theorem table_normalized (α β γ x y : Bool) :
    (∀ a b, 0 ≤ probability α β γ x y a b) ∧
      (∑ a, ∑ b, probability α β γ x y a b) = 1 := by
  constructor
  · intro a b
    unfold probability
    split <;> norm_num
  · have hm (a : Bool) := (uniform_margins α β γ x y a false).1
    simp only [hm, Fintype.sum_bool]
    norm_num

/-- No deterministic local response pair can have support only on the
permitted outcomes of any of the eight PR tables. -/
theorem support_not_local (α β γ : Bool) (A B : Bool → Bool) :
    ¬ (∀ x y, (A x ^^ B y) = target α β γ x y) := by
  intro h
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  cases α <;> cases β <;> cases γ <;>
    cases ha₀ : A false <;> cases ha₁ : A true <;>
    cases hb₀ : B false <;> cases hb₁ : B true <;>
    simp_all [target]

end QatlibQuantumEntanglement.Papers.NsBoundary22
