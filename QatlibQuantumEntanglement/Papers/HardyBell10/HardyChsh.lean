module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Hardy and Cabello gaps in the CHSH expression

Xiang, arXiv:1007.0072v2, Eqs. (5)–(8), (12), (14), and (16).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HardyBell10

/-- A binary table is indexed by Alice's setting, Bob's setting, Alice's
output and Bob's output. False represents the positive sign. -/
abbrev Table := Bool → Bool → Bool → Bool → ℝ

/-- Normalization and the two setting-independent positive-output marginals. -/
def NoSignaling (p : Table) : Prop :=
  (∀ x y, p x y false false + p x y false true + p x y true false +
    p x y true true = 1) ∧
  (∀ x, p x false false false + p x false false true =
    p x true false false + p x true false true) ∧
  (∀ y, p false y false false + p false y true false =
    p true y false false + p true y true false)

/-- Mean product of two signed binary outputs. -/
def correlation (p : Table) (x y : Bool) : ℝ :=
  p x y false false - p x y false true - p x y true false + p x y true true

/-- The sign convention of Eq. (12). -/
def bell (p : Table) : ℝ :=
  -correlation p false false - correlation p false true - correlation p true false +
    correlation p true true

/-- The exact noisy Hardy identity, keeping the two forbidden-event terms. -/
theorem bell_eq_event_gap (p : Table) (hp : NoSignaling p) :
    bell p = 2 + 4 * (p true true true true - p false false false false -
      p true false true true - p false true true true) := by
  obtain ⟨normalized, alice, bob⟩ := hp
  unfold bell correlation
  linarith [normalized false false, normalized false true, normalized true false, normalized true true,
    alice false, alice true, bob false, bob true]

/-- At the two forbidden-event zeros the CHSH value is determined exactly
by the Cabello gap, including the Hardy case in which the baseline vanishes. -/
theorem bell_eq_cabello (p : Table) (hp : NoSignaling p)
    (h10 : p true false true true = 0) (h01 : p false true true true = 0) :
    bell p = 2 + 4 * (p true true true true - p false false false false) := by
  rw [bell_eq_event_gap p hp, h10, h01, sub_zero, sub_zero]

/-- A positive Cabello gap certifies a strict violation of the stated CHSH bound. -/
theorem bell_violation_of_gap (p : Table) (hp : NoSignaling p)
    (h10 : p true false true true = 0) (h01 : p false true true true = 0)
    (hgap : p false false false false < p true true true true) :
    2 < bell p := by
  rw [bell_eq_cabello p hp h10 h01]
  linarith

end QatlibQuantumEntanglement.Papers.HardyBell10
