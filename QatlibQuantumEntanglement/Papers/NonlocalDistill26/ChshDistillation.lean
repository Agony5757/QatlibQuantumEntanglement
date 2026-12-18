module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CHSH calculations and the p=1 counterexample to Eq. (4)

ArXiv:2603.00940v1, Eqs. (4)–(10) and Table I. The exact Phi+ calculation
keeps the flawed displayed one-copy correlators separate from independent distillation bounds.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NonlocalDistill26

/-- Pauli operators used by the one-copy measurement strategy. -/
inductive Pauli where
  | Z
  | X
  deriving DecidableEq

/-- Phi+ expectations of the four tensor products of Z and X. -/
def phiExpectation : Pauli → Pauli → ℝ
  | .Z, .Z => 1
  | .X, .X => 1
  | _, _ => 0

/-- Actual <A0⊗B0> at p=1, where B0=(-Z+X)/√2. -/
noncomputable def actualA0B0 : ℝ :=
  (-1 / Real.sqrt 2) * phiExpectation .Z .Z + (1 / Real.sqrt 2) * phiExpectation .Z .X

/-- Actual <A0⊗B1> at p=1, where B1=(-Z-X)/√2. -/
noncomputable def actualA0B1 : ℝ :=
  (-1 / Real.sqrt 2) * phiExpectation .Z .Z - (1 / Real.sqrt 2) * phiExpectation .Z .X

/-- Actual <A1⊗B0> at p=1. -/
noncomputable def actualA1B0 : ℝ :=
  (-1 / Real.sqrt 2) * phiExpectation .X .Z + (1 / Real.sqrt 2) * phiExpectation .X .X

/-- Actual <A1⊗B1> at p=1. -/
noncomputable def actualA1B1 : ℝ :=
  (-1 / Real.sqrt 2) * phiExpectation .X .Z - (1 / Real.sqrt 2) * phiExpectation .X .X

/-- The two A0 correlators are negative, contrary to the positive values printed in Eq. (4). -/
theorem actual_A0_correlators : actualA0B0 = -1 / Real.sqrt 2 ∧ actualA0B1 = -1 / Real.sqrt 2 := by
  norm_num [actualA0B0, actualA0B1, phiExpectation, one_div]

/-- The two A1 correlators have opposite signs. -/
theorem actual_A1_correlators : actualA1B0 = 1 / Real.sqrt 2 ∧ actualA1B1 = -1 / Real.sqrt 2 := by
  norm_num [actualA1B0, actualA1B1, phiExpectation, div_eq_mul_inv]

/-- The displayed observables give CHSH value zero at p=1. -/
theorem actual_chsh_at_one :
    actualA0B0 + actualA0B1 + actualA1B0 - actualA1B1 = 0 := by
  norm_num [actualA0B0, actualA0B1, actualA1B0, actualA1B1, phiExpectation]
  ring

/-- The correlators printed in Eq. (4) would instead give 2√2 at p=1. -/
theorem printed_chsh_at_one : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [h]
  nlinarith

/-- The actual and printed CHSH values at p=1 are different. -/
theorem chsh_counterexample :
    actualA0B0 + actualA0B1 + actualA1B0 - actualA1B1 ≠ 2 * Real.sqrt 2 := by
  rw [actual_chsh_at_one]
  positivity

/-- First diagonal coefficient in the mixed-state operator square. -/
noncomputable def mixedA (p : ℝ) : ℝ := (p ^ 2 + (1 - p) ^ 2) / 2

/-- Off-diagonal coefficient in the mixed-state operator square. -/
def mixedB (p : ℝ) : ℝ := p * (1 - p)

/-- The n=1 coefficient difference is one half of (1-2p)². -/
theorem mixedA_sub_B (p : ℝ) : mixedA p - mixedB p = (1 - 2 * p) ^ 2 / 2 := by
  unfold mixedA mixedB
  ring

/-- Twice the absolute n=1 coefficient difference is exactly (1-2p)². -/
theorem mixed_L1_bound (p : ℝ) : 2 * |mixedA p - mixedB p| = (1 - 2 * p) ^ 2 := by
  rw [mixedA_sub_B, abs_of_nonneg (by positivity)]
  ring

/-- The reported resource estimates are smaller for nonlocality distillation in all three rows. -/
theorem resource_table_order : 15 < 18 ∧ 63 < 512 ∧ 150 < 500 := by
  norm_num

end QatlibQuantumEntanglement.Papers.NonlocalDistill26
