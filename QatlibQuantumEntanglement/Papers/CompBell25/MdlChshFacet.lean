module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite measurement-dependent CHSH Bell functional

ArXiv:2510.08423v2, Claim 2.7 and Eqs. (2.12)–(2.13).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CompBell25

/-- A deterministic local strategy selects one outcome pair at each
question, with the prescribed measurement-dependent question weights. -/
def event (p : Bool → Bool → ℝ) (a b : Bool → Bool) (o₁ o₂ x y : Bool) : ℝ :=
  if a x = o₁ ∧ b y = o₂ then p x y else 0

/-- The four coefficients in the source's MDL inequality. -/
def expression (l h : ℝ) (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  l * p false false false false -
    h * (p false true false true + p true false true false + p false false true true)

private theorem deterministic_core (l h p₀ p₁ p₂ p₃ : ℝ)
    (hl : 0 ≤ l) (hh : l ≤ h)
    (h₀ : l ≤ p₀ ∧ p₀ ≤ h) (h₁ : l ≤ p₁ ∧ p₁ ≤ h)
    (h₂ : l ≤ p₂ ∧ p₂ ≤ h) (h₃ : l ≤ p₃ ∧ p₃ ≤ h)
    (a₀ a₁ b₀ b₁ : Bool) :
    expression l h
      (event (fun x y => if x then if y then p₃ else p₂ else if y then p₁ else p₀)
        (fun x => if x then a₁ else a₀) (fun y => if y then b₁ else b₀)) ≤ 0 := by
  have hh' := hl.trans hh
  have hc := mul_le_mul_of_nonneg_left h₀.2 hl
  have hn₁ := mul_nonneg hh' (hl.trans h₁.1)
  have hn₂ := mul_nonneg hh' (hl.trans h₂.1)
  have hn₃ := mul_nonneg hh' (hl.trans h₃.1)
  have ha₁ := mul_le_mul_of_nonneg_left h₁.1 hh'
  have ha₂ := mul_le_mul_of_nonneg_left h₂.1 hh'
  have ha₃ := mul_le_mul_of_nonneg_left h₃.1 hh'
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    norm_num [expression,event,mul_add] <;> linarith [mul_comm l h]

/-- For every deterministic response and bounded setting weights, the
specific four-term measurement-dependent functional is nonpositive. -/
theorem deterministic_bound (l h : ℝ) (p : Bool → Bool → ℝ) (a b : Bool → Bool)
    (hl : 0 ≤ l) (hh : l ≤ h) (hp : ∀ x y, l ≤ p x y ∧ p x y ≤ h) :
    expression l h (event p a b) ≤ 0 := by
  have he (f : Bool → Bool) : (fun x => if x then f true else f false) = f := by
    funext x
    cases x <;> rfl
  have hp' : (fun x y => if x then if y then p true true else p true false else
      if y then p false true else p false false) = p := by
    funext x y
    cases x <;> cases y <;> rfl
  simpa only [he,hp'] using deterministic_core l h _ _ _ _ hl hh
    (hp false false) (hp false true) (hp true false) (hp true true)
    (a false) (a true) (b false) (b true)

/-- Finite nonnegative mixtures of bounded local response distributions
obey the same functional inequality. -/
theorem mixture_bound {H : Type*} [Fintype H] (l h : ℝ) (q : H → ℝ)
    (p : H → Bool → Bool → ℝ) (a b : H → Bool → Bool)
    (hl : 0 ≤ l) (hh : l ≤ h) (hq : ∀ k, 0 ≤ q k)
    (hp : ∀ k x y, l ≤ p k x y ∧ p k x y ≤ h) :
    expression l h (fun o₁ o₂ x y => ∑ k, q k * event (p k) (a k) (b k) o₁ o₂ x y) ≤ 0 := by
  have he : expression l h (fun o₁ o₂ x y => ∑ k, q k * event (p k) (a k) (b k) o₁ o₂ x y) =
      ∑ k, q k * expression l h (event (p k) (a k) (b k)) := by
    unfold expression
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hq k)
    (deterministic_bound l h (p k) (a k) (b k) hl hh (hp k))

end QatlibQuantumEntanglement.Papers.CompBell25
