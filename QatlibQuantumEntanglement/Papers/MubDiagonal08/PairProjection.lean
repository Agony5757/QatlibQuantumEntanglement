module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasisPpt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The PPT projection of a complementary GHZ probability pair

Jafarizadeh, Mahdian, Heshmati and Aghayari, arXiv:0801.3100v1,
§2, Eqs. (2.4), (2.7)–(2.13). Both projection inequalities are
sufficient for a positive trace-one completion with three positive
single-qubit partial transposes.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubDiagonal08

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

private abbrev flipBit : Bool ≃ Bool := Bool.involutive_not.toPerm

private abbrev flipPair : (Bool × Bool) ≃ (Bool × Bool) :=
  Equiv.prodCongr flipBit flipBit

private theorem flipPair_involutive : Function.Involutive flipPair := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Eq. (2.4), ordered by the last two bits of the leading zero ket
and by the sign of its complementary partner. -/
noncomputable def diagonalState (w : (Bool × Bool) → Bool → ℝ) :
    Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ :=
  mixture (Equiv.prodCongr Bool.involutive_not.toPerm Bool.involutive_not.toPerm) w

/-- The three one-qubit partial transposes, in the computational basis
for the first two and in the swapped low-bit basis for the third. -/
def AllPartialTransposesPositive
    (X : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ) : Prop :=
  (partialTransposeRef X).PosSemidef ∧ (partialTransposeLowLeft X).PosSemidef ∧
    (partialTransposeOnLow (Equiv.prodComm Bool Bool) X).PosSemidef

/-- Equations (2.7)–(2.11): every pair's absolute probability difference is
bounded by each of the three other pairs' sums. -/
theorem allPartialTransposesPositive_iff (w : (Bool × Bool) → Bool → ℝ) :
    AllPartialTransposesPositive (diagonalState w) ↔
      ∀ p q, p ≠ q → |w q false - w q true| ≤ w p false + w p true := by
  have hrel : ∀ a : Bool × Bool,
      Equiv.prodComm Bool Bool (Equiv.prodCongr flipBit flipBit a) =
        flipPair (Equiv.prodComm Bool Bool a) := by rintro ⟨a, b⟩; rfl
  unfold AllPartialTransposesPositive diagonalState
  change ((partialTransposeRef (mixture flipPair w)).PosSemidef ∧
    (partialTransposeLowLeft (mixture flipPair w)).PosSemidef ∧
    (partialTransposeOnLow (Equiv.prodComm Bool Bool) (mixture flipPair w)).PosSemidef) ↔ _
  rw [partialTranspose_mixture_posSemidef_iff flipPair flipPair_involutive,
    partialTransposeLowLeft_mixture_posSemidef_iff flipBit Bool.involutive_not flipBit,
    partialTransposeOnLow_mixture_posSemidef_iff (Equiv.prodComm Bool Bool) flipPair
      flipBit Bool.involutive_not flipBit hrel]
  constructor
  · rintro ⟨hA, hB, hC⟩ ⟨a, b⟩ ⟨c, d⟩ h
    change ∀ p : Bool × Bool,
      |w (!p.1, !p.2) false - w (!p.1, !p.2) true| ≤ w p false + w p true at hA
    change ∀ x y, |w (!x, y) false - w (!x, y) true| ≤ w (x, y) false + w (x, y) true at hB
    change ∀ p : Bool × Bool,
      |w (p.1, !p.2) false - w (p.1, !p.2) true| ≤ w p false + w p true at hC
    have ha := hA (a, b)
    have hb := hB a b
    have hc := hC (a, b)
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩
      exact h _ _ (by cases a <;> cases b <;> decide)
    · intro a b
      exact h _ _ (by cases a <;> cases b <;> decide)
    · rintro ⟨a, b⟩
      exact h _ _ (by cases a <;> cases b <;> decide)

private noncomputable def completion (x y : ℝ) (p : Bool × Bool) (s : Bool) : ℝ :=
  if p = (false, false) then (if s then y else x) else (1 - x - y) / 6

/-- Equations (2.12)–(2.13) describe the exact projection on one probability
pair. The other six entries can all be chosen equal. -/
theorem exists_ppt_completion_iff (x y : ℝ) :
    (∃ w : (Bool × Bool) → Bool → ℝ, (∀ p s, 0 ≤ w p s) ∧
      (∑ p, ∑ s, w p s) = 1 ∧ AllPartialTransposesPositive (diagonalState w) ∧
      w (false, false) false = x ∧ w (false, false) true = y) ↔
      0 ≤ x ∧ 0 ≤ y ∧ 4 * x - 2 * y ≤ 1 ∧ 4 * y - 2 * x ≤ 1 := by
  constructor
  · rintro ⟨w, hw, hsum, hppt, rfl, rfl⟩
    rw [allPartialTransposesPositive_iff] at hppt
    have h01 := abs_le.mp (hppt (false, true) (false, false) (by decide))
    have h10 := abs_le.mp (hppt (true, false) (false, false) (by decide))
    have h11 := abs_le.mp (hppt (true, true) (false, false) (by decide))
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    exact ⟨hw _ _, hw _ _, by linarith [h01.2, h10.2, h11.2],
      by linarith [h01.1, h10.1, h11.1]⟩
  · rintro ⟨hx, hy, hxy, hyx⟩
    have hrest : 0 ≤ (1 - x - y) / 6 := by linarith
    have hdiff : |x - y| ≤ 2 * ((1 - x - y) / 6) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨completion x y, ?_, ?_, ?_, rfl, rfl⟩
    · rintro ⟨a, b⟩ s
      cases a <;> cases b <;> cases s <;> simp [completion, hx, hy, hrest]
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [completion]
      ring
    · rw [allPartialTransposesPositive_iff]
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [completion] <;> linarith

end QatlibQuantumEntanglement.Papers.MubDiagonal08
