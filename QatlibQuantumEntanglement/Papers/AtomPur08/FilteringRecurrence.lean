module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic filtering and recurrence scalar identities

ArXiv:0809.0867v1, §§III–V. Cavity dynamics, optical operators and numerical
noise simulations remain outside these finite probability identities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AtomPur08

/-- Success probability of the mixed-state filter in Eqs. (3.4)–(3.5). -/
noncomputable def filterSuccess (F eps : ℝ) : ℝ := F * eps ^ 2 + (1 - F) * eps ^ 4

theorem filterSuccess_pos {F eps : ℝ} (hF : 0 < F) (hF1 : F ≤ 1) (he : eps ≠ 0) :
    0 < filterSuccess F eps := by
  unfold filterSuccess
  positivity

theorem filterSuccess_zero_eps (F : ℝ) : filterSuccess F 0 = 0 := by
  norm_num [filterSuccess]

noncomputable def filterFidelity (F eps : ℝ) : ℝ := F * eps ^ 2 / filterSuccess F eps

theorem filterFidelity_perfect {eps : ℝ} (he : eps ≠ 0) : filterFidelity 1 eps = 1 := by
  have h : filterSuccess 1 eps = eps ^ 2 := by
    unfold filterSuccess
    ring
  rw [filterFidelity, h]
  simpa using div_self (pow_ne_zero 2 he)

/-- The exact gain numerator for the mixed-state filter. -/
theorem filterFidelity_gain {F eps : ℝ} (hd : filterSuccess F eps ≠ 0) :
    filterFidelity F eps - F = F * (1 - F) * eps ^ 2 * (1 - eps ^ 2) / filterSuccess F eps := by
  unfold filterFidelity
  field_simp [hd]
  unfold filterSuccess
  ring

theorem filterFidelity_gt {F eps : ℝ} (hF0 : 0 < F) (hF1 : F < 1)
    (he0 : 0 < eps) (he1 : eps < 1) : F < filterFidelity F eps := by
  have hd : 0 < filterSuccess F eps := filterSuccess_pos hF0 hF1.le (ne_of_gt he0)
  have he2 : eps ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (by linarith : 0 < 1 + eps)]
  rw [← sub_pos, filterFidelity_gain (ne_of_gt hd)]
  exact div_pos (by positivity) hd

/-- Recurrence success denominator from the two Bell-diagonal inputs. -/
noncomputable def recurrenceSuccess (A B C D A' B' C' D' : ℝ) : ℝ :=
  (A + D) * (A' + D') + (B + C) * (B' + C')

theorem recurrenceSuccess_nonneg {A B C D A' B' C' D' : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hC' : 0 ≤ C') (hD' : 0 ≤ D') :
    0 ≤ recurrenceSuccess A B C D A' B' C' D' := by
  unfold recurrenceSuccess
  positivity

/-- The reported approximate BSM/POVM fidelity relation is a square. -/
noncomputable def bsmFidelity (povm : ℝ) : ℝ := povm ^ 2

theorem bsmFidelity_le {povm : ℝ} (h0 : 0 ≤ povm) (h1 : povm ≤ 1) :
    bsmFidelity povm ≤ povm := by
  unfold bsmFidelity
  nlinarith

theorem bsmFidelity_nonneg (povm : ℝ) : 0 ≤ bsmFidelity povm := by
  unfold bsmFidelity
  positivity

theorem reported_povm_accuracy : (0.99 : ℝ) < 1 := by norm_num

end QatlibQuantumEntanglement.Papers.AtomPur08
