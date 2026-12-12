module

public import QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation
import Mathlib.Tactic.Linarith

/-!
# Weak optimality by a minimum product expectation

Wang, Xu, Campbell and Severini, arXiv:1407.0870v3, §3,
Eqs. (9)–(10) and Remark 2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeakOptimal14

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Unit product expectations are all nonnegative at and below the attained minimum shift. -/
theorem shift_productNonnegative_iff {σ : Matrix (A × B) (A × B) ℂ} {c : ℝ}
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hmin : ∀ x : EuclideanSpace ℂ A, ∀ y : EuclideanSpace ℂ B,
      ‖x‖ = 1 → ‖y‖ = 1 → productExpectation σ a b ≤ productExpectation σ x y) :
    (∀ x : EuclideanSpace ℂ A, ∀ y : EuclideanSpace ℂ B,
      ‖x‖ = 1 → ‖y‖ = 1 → 0 ≤ productExpectation (σ - (c : ℂ) • 1) x y) ↔
      c ≤ productExpectation σ a b := by
  constructor
  · intro h
    have hs := h a b ha hb
    rw [productExpectation_sub_identity σ c a b ha hb] at hs
    exact sub_nonneg.mp hs
  · intro h x y hx hy
    rw [productExpectation_sub_identity σ c x y hx hy]
    exact sub_nonneg.mpr (h.trans (hmin x y hx hy))

/-- The shift in Eq. (10) is attained and gives a zero expectation on
a unit product ket. Every larger shift has a negative product direction. -/
theorem exists_weaklyOptimal_identityShift [Nonempty A] [Nonempty B]
    (σ : Matrix (A × B) (A × B) ℂ) :
    ∃ c : ℝ, ∃ a : EuclideanSpace ℂ A, ∃ b : EuclideanSpace ℂ B,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ productExpectation (σ - (c : ℂ) • 1) a b = 0 ∧
      (∀ x : EuclideanSpace ℂ A, ∀ y : EuclideanSpace ℂ B,
        ‖x‖ = 1 → ‖y‖ = 1 → 0 ≤ productExpectation (σ - (c : ℂ) • 1) x y) ∧
      (∀ d : ℝ, c < d → productExpectation (σ - (d : ℂ) • 1) a b < 0) := by
  obtain ⟨a, b, ha, hb, hmin⟩ := exists_productExpectation_min σ
  let c := productExpectation σ a b
  refine ⟨c, a, b, ha, hb, ?_, (shift_productNonnegative_iff a b ha hb hmin).mpr le_rfl, ?_⟩
  · rw [productExpectation_sub_identity σ c a b ha hb, sub_self]
  · intro d hd
    rw [productExpectation_sub_identity σ d a b ha hb]
    exact sub_neg.mpr hd

/-- Tightening an initially product-nonnegative witness at the minimum
preserves every negative expectation on a trace-one operator. -/
theorem tighten_identityShift_preserves_detection
    {σ ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.trace = 1) {c d : ℝ} (hcd : c ≤ d)
    (h : ((σ - (c : ℂ) • 1) * ρ).trace.re < 0) :
    ((σ - (d : ℂ) • 1) * ρ).trace.re < 0 := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, hρ,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h ⊢
  linarith

end QatlibQuantumEntanglement.Papers.WeakOptimal14
