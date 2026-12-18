module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Bell labels and modified blind-computation angles

ArXiv:1302.3786v2, hashing protocol and modified D1′–D4′.
The finite bijections do not by themselves constitute a composable-security proof.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BlindDist13

/-- Angles in units of π/4, with the Pauli X/Z labels of the retained Bell pair. -/
def modifiedAngle (theta : ZMod 8) (x z : Bool) : ZMod 8 :=
  (if x then -theta else theta) + if z then 4 else 0

private theorem four_add_four : (4 : ZMod 8) + 4 = 0 := by decide

/-- Repeating the same Pauli-dependent modification restores the original angle. -/
theorem modifiedAngle_involutive (theta : ZMod 8) (x z : Bool) :
    modifiedAngle (modifiedAngle theta x z) x z = theta := by
  cases x <;> cases z <;> simp [modifiedAngle, add_assoc, four_add_four]

/-- For every retained Bell label, every possible blind angle is reached. -/
theorem modifiedAngle_surjective (x z : Bool) (phi : ZMod 8) :
    ∃ theta, modifiedAngle theta x z = phi := by
  refine ⟨modifiedAngle phi x z, modifiedAngle_involutive phi x z⟩

/-- The correction bit for the second server after Bob1's measurement. -/
def correctedAngle (theta : ZMod 8) (b : Bool) : ZMod 8 := theta + if b then 4 else 0

theorem correctedAngle_involutive (theta : ZMod 8) (b : Bool) :
    correctedAngle (correctedAngle theta b) b = theta := by
  cases b <;> simp [correctedAngle, add_assoc, four_add_four]

/-- A random binary result masks a bit without changing the masked bit's recoverability. -/
theorem measurement_pad_roundtrip (b r : Bool) : ((b.xor r).xor r) = b := by
  cases b <;> cases r <;> rfl

/-- Hashing consumes n−m pairs in the ideal remaining-pair accounting. -/
theorem hashing_consumption {n m : ℕ} (h : m ≤ n) : (n - m) + m = n := by
  exact Nat.sub_add_cancel h

theorem hashing_remaining {n m : ℕ} (h : m ≤ n) : n - (n - m) = m := by
  exact Nat.sub_sub_self h

/-- Coefficients of the Werner Bell mixture in the paper's convention. -/
noncomputable def wernerGood (F : ℝ) : ℝ := F

noncomputable def wernerOther (F : ℝ) : ℝ := (1 - F) / 3

theorem werner_weights_normalized (F : ℝ) : wernerGood F + 3 * wernerOther F = 1 := by
  unfold wernerGood wernerOther
  field_simp
  ring

theorem werner_perfect : wernerGood 1 = 1 ∧ wernerOther 1 = 0 := by
  norm_num [wernerGood, wernerOther]

end QatlibQuantumEntanglement.Papers.BlindDist13
