module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The bilocal square-root bound for finite independent sources

Branciard et al., arXiv:1112.4502v1, Eqs. (2), (18)–(23).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BilocalBranc11

/-- The normalized sum or difference of the endpoint conditional correlators. -/
noncomputable def edge (difference : Bool) (x y : ℝ) : ℝ :=
  if difference then (x - y) / 2 else (x + y) / 2

/-- A score using the product of two finite, independent source weights. -/
noncomputable def score {L M : Type*} [Fintype L] [Fintype M]
    (p : L → ℝ) (q : M → ℝ) (A : Bool → L → ℝ) (C : Bool → M → ℝ)
    (B : Bool → L → M → ℝ) (difference : Bool) : ℝ :=
  ∑ l, ∑ m, p l * q m * edge difference (A false l) (A true l) *
    B difference l m * edge difference (C false m) (C true m)

/-- The edge budgets satisfy the local scalar bound. -/
theorem edge_budget (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |edge false x y| + |edge true x y| ≤ 1 := by
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  simp only [edge, Bool.false_eq_true, ite_false, ite_true]
  rcases le_total 0 ((x + y) / 2) with h₀ | h₀ <;>
    rcases le_total 0 ((x - y) / 2) with h₁ | h₁
  · rw [abs_of_nonneg h₀, abs_of_nonneg h₁]
    linarith
  · rw [abs_of_nonneg h₀, abs_of_nonpos h₁]
    linarith
  · rw [abs_of_nonpos h₀, abs_of_nonneg h₁]
    linarith
  · rw [abs_of_nonpos h₀, abs_of_nonpos h₁]
    linarith

private noncomputable def moment {L : Type*} [Fintype L] (p : L → ℝ)
    (A : Bool → L → ℝ) (d : Bool) : ℝ :=
  ∑ l, p l * |edge d (A false l) (A true l)|

private theorem moment_nonneg {L : Type*} [Fintype L] (p : L → ℝ)
    (A : Bool → L → ℝ) (d : Bool) (hp : ∀ l, 0 ≤ p l) :
    0 ≤ moment p A d :=
  Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (abs_nonneg _)

private theorem moment_add_le {L : Type*} [Fintype L] (p : L → ℝ)
    (A : Bool → L → ℝ) (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l = 1) (hA : ∀ b l, |A b l| ≤ 1) :
    moment p A false + moment p A true ≤ 1 := by
  rw [moment, moment, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ l, p l := Finset.sum_le_sum fun l _ => by
      rw [← mul_add]
      simpa using mul_le_mul_of_nonneg_left
        (edge_budget _ _ (hA false l) (hA true l)) (hp l)
    _ = 1 := hs

private theorem score_le_moments {L M : Type*} [Fintype L] [Fintype M]
    (p : L → ℝ) (q : M → ℝ) (A : Bool → L → ℝ) (C : Bool → M → ℝ)
    (B : Bool → L → M → ℝ) (d : Bool) (hp : ∀ l, 0 ≤ p l)
    (hq : ∀ m, 0 ≤ q m) (hB : ∀ b l m, |B b l m| ≤ 1) :
    |score p q A C B d| ≤ moment p A d * moment q C d := by
  unfold score moment
  calc
    _ ≤ ∑ l, |∑ m, p l * q m * edge d (A false l) (A true l) *
        B d l m * edge d (C false m) (C true m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, ∑ m, (p l * |edge d (A false l) (A true l)|) *
        (q m * |edge d (C false m) (C true m)|) := by
      apply Finset.sum_le_sum
      intro l _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      simp only [abs_mul, abs_of_nonneg (hp l), abs_of_nonneg (hq m)]
      calc
        _ ≤ p l * q m * |edge d (A false l) (A true l)| * 1 *
              |edge d (C false m) (C true m)| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB d l m)
              (mul_nonneg (mul_nonneg (hp l) (hq m)) (abs_nonneg _))) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]

private theorem sqrt_product_budget (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a + b ≤ 1) (h₂ : c + d ≤ 1) :
    Real.sqrt (a*c) + Real.sqrt (b*d) ≤ 1 := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb]
  have h : (a + b) * (c + d) ≤ 1 := by
    simpa using mul_le_mul h₁ h₂ (add_nonneg hc hd) zero_le_one
  apply (sq_le_sq₀
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) zero_le_one).mp
  calc
    _ ≤ (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d)^2 +
        (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ((Real.sqrt a)^2 + (Real.sqrt b)^2) * ((Real.sqrt c)^2 + (Real.sqrt d)^2) := by ring
    _ = (a + b) * (c + d) := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
    _ ≤ _ := by simpa using h

/-- The square roots of the two finite bilocal correlators sum to at most one. -/
theorem bilocal_inequality {L M : Type*} [Fintype L] [Fintype M]
    (p : L → ℝ) (q : M → ℝ) (A : Bool → L → ℝ) (C : Bool → M → ℝ)
    (B : Bool → L → M → ℝ) (hp : ∀ l, 0 ≤ p l) (hq : ∀ m, 0 ≤ q m)
    (hpn : ∑ l, p l = 1) (hqn : ∑ m, q m = 1)
    (hA : ∀ b l, |A b l| ≤ 1) (hC : ∀ b m, |C b m| ≤ 1)
    (hB : ∀ b l m, |B b l m| ≤ 1) :
    Real.sqrt |score p q A C B false| + Real.sqrt |score p q A C B true| ≤ 1 := by
  refine (add_le_add (Real.sqrt_le_sqrt (score_le_moments p q A C B false hp hq hB))
    (Real.sqrt_le_sqrt (score_le_moments p q A C B true hp hq hB))).trans ?_
  exact sqrt_product_budget _ _ _ _
    (moment_nonneg p A false hp) (moment_nonneg p A true hp)
    (moment_nonneg q C false hq) (moment_nonneg q C true hq)
    (moment_add_le p A hp hpn hA) (moment_add_le q C hq hqn hC)

end QatlibQuantumEntanglement.Papers.BilocalBranc11
