module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic-ensemble odd-parity concentration and same-parity purification

ArXiv:1403.4660v2, §III B and §IV: two odd-parity branches have equal unnormalized weight,
while same-parity purification retains the squared bit-flip weights.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EnsembleDist14

/-- Ideal success probability of the unknown-parameter odd-parity concentration step. -/
def oddParityProbability (a b : ℝ) : ℝ := 2 * a ^ 2 * b ^ 2

/-- Ideal success probability of the complementary even-parity branch. -/
def evenParityProbability (a b : ℝ) : ℝ := a ^ 4 + b ^ 4

/-- Odd and even outcomes exhaust a normalized pair of identical Schmidt states. -/
theorem parity_probabilities_add_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    oddParityProbability a b + evenParityProbability a b = 1 := by
  calc
    oddParityProbability a b + evenParityProbability a b = (a ^ 2 + b ^ 2) ^ 2 := by
      unfold oddParityProbability evenParityProbability
      ring
    _ = 1 := by rw [h]; norm_num

/-- Eq. (27) is the odd-parity probability after substituting `a²+b²=1`. -/
theorem oddParityProbability_eq_twice_sub {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    oddParityProbability a b = 2 * (a ^ 2 - a ^ 4) := by
  have hb : b ^ 2 = 1 - a ^ 2 := by linarith
  unfold oddParityProbability
  rw [hb]
  ring

/-- Equal odd-parity branch weights normalize by the ideal success probability. -/
theorem odd_branch_weights_add_one {a b : ℝ} (h : oddParityProbability a b ≠ 0) :
    (a ^ 2 * b ^ 2) / oddParityProbability a b +
      (a ^ 2 * b ^ 2) / oddParityProbability a b = 1 := by
  have hx : a * b ≠ 0 := by
    intro hx
    have hxsq : a ^ 2 * b ^ 2 = 0 := by
      calc
        a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
        _ = 0 := by rw [hx]; norm_num
    apply h
    unfold oddParityProbability
    calc
      2 * a ^ 2 * b ^ 2 = 2 * (a ^ 2 * b ^ 2) := by ring
      _ = 0 := by rw [hxsq]; norm_num
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hx).1
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hx).2
  unfold oddParityProbability at *
  field_simp [ha, hb]
  ring

/-- Success denominator for the bit-flip same-parity purification step. -/
def purificationDenominator (f : ℝ) : ℝ := f ^ 2 + (1 - f) ^ 2

/-- Output fidelity of the bit-flip same-parity purification step. -/
noncomputable def purificationFidelity (f : ℝ) : ℝ := f ^ 2 / purificationDenominator f

/-- The purification denominator is positive away from the two extreme noise endpoints. -/
theorem purificationDenominator_pos {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    0 < purificationDenominator f := by
  unfold purificationDenominator
  positivity

/-- Same-parity purification strictly increases fidelity for `1/2 < f < 1`. -/
theorem purificationFidelity_gt {f : ℝ} (hf : 1 / 2 < f) (hf1 : f < 1) :
    f < purificationFidelity f := by
  have hf0 : 0 < f := by linarith
  have hden := purificationDenominator_pos hf0 hf1
  unfold purificationFidelity
  rw [lt_div_iff₀ hden]
  have hprod : 0 < f * (1 - f) * (2 * f - 1) :=
    mul_pos (mul_pos hf0 (sub_pos.mpr hf1)) (by linarith)
  unfold purificationDenominator
  nlinarith

/-- The accepted target and error weights account for all accepted probability. -/
theorem purification_weights_add_one {f : ℝ} (h : purificationDenominator f ≠ 0) :
    purificationFidelity f + (1 - f) ^ 2 / purificationDenominator f = 1 := by
  unfold purificationFidelity purificationDenominator at *
  field_simp

end QatlibQuantumEntanglement.Papers.EnsembleDist14
