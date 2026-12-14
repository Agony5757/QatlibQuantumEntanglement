module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy-bounded randomness witness and its optical violation

ArXiv:1904.04819v2, Eqs. (3)–(7): the bounded-energy witness `|p(0|0) - p(1|0) - p(0|1) + p(1|1)|`
and the coherent-state homodyne statistics that violate it.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EnergyQrng19

/-- Eq. (3) witness expression for `p x b = p(b|x)`. -/
noncomputable def witnessExpr (p : Fin 2 → Fin 2 → ℝ) : ℝ :=
  |p 0 0 - p 0 1 - p 1 0 + p 1 1|

/-- For normalized outcome probabilities the Eq. (3) expression is twice the gap between the
two click probabilities. -/
theorem witnessExpr_eq (p : Fin 2 → Fin 2 → ℝ) (hnorm : ∀ x, p x 0 + p x 1 = 1) :
    witnessExpr p = 2 * |p 1 1 - p 0 1| := by
  have h0 : p 0 0 = 1 - p 0 1 := by linarith [hnorm 0]
  have h1 : p 1 0 = 1 - p 1 1 := by linarith [hnorm 1]
  unfold witnessExpr
  rw [h0, h1]
  have h : |(1 - p 0 1) - p 0 1 - (1 - p 1 1) + p 1 1| = |2 * (p 1 1 - p 0 1)| := by
    congr 1
    ring
  rw [h, abs_mul, abs_of_pos (by norm_num)]

/-- Eq. (3): nonnegative energy bounds with `p(1|x) ≤ ω_x` imply the witness bound
`≤ 2 (ω₀ + ω₁)`. -/
theorem energy_bound (p : Fin 2 → Fin 2 → ℝ) (ω : Fin 2 → ℝ) (hnorm : ∀ x, p x 0 + p x 1 = 1)
    (hp : ∀ x, 0 ≤ p x 1) (hω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, p x 1 ≤ ω x) :
    witnessExpr p ≤ 2 * (ω 0 + ω 1) := by
  rw [witnessExpr_eq p hnorm]
  have h1 : |p 1 1 - p 0 1| ≤ ω 0 + ω 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp 0, hp 1, hω0 0, hω0 1, hω 0, hω 1]
  linarith

/-- Coherent-state statistics of Eqs. (4)–(5) for real amplitudes: the vacuum input never
clicks and the signal input `t α + r β` misses a click with probability `e^{-η |tα + rβ|²}`. -/
noncomputable def quantumP (η t r α β : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => Real.exp (-η * (r * β) ^ 2)
  | 0, 1 => 1 - Real.exp (-η * (r * β) ^ 2)
  | 1, 0 => Real.exp (-η * (t * α + r * β) ^ 2)
  | 1, 1 => 1 - Real.exp (-η * (t * α + r * β) ^ 2)

/-- The coherent-state click and no-click probabilities sum to `1` for both inputs. -/
theorem quantumP_norm (η t r α β : ℝ) (x : Fin 2) :
    quantumP η t r α β x 0 + quantumP η t r α β x 1 = 1 := by
  match x with
  | 0 => simp [quantumP]
  | 1 => simp [quantumP]

/-- Eq. (7): the quantum statistics turn Eq. (3) into the printed difference of no-click
probabilities. -/
theorem quantum_witness (η t r α β : ℝ) :
    witnessExpr (quantumP η t r α β) =
      2 * |Real.exp (-η * (t * α + r * β) ^ 2) - Real.exp (-η * (r * β) ^ 2)| := by
  rw [witnessExpr_eq _ (quantumP_norm η t r α β)]
  congr 1
  simp only [quantumP]
  rw [abs_sub_comm]
  congr 1
  ring

/-- For every `0 < η ≤ 1/10`, `0 < t ≤ 1` and `r > 0`, the choice `α = η t / 2`, `β = 1 / r`
with energy bounds `ω₀ = 0`, `ω₁ = |α|²` violates Eq. (3). -/
theorem quantum_violation (η t r : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 10) (ht0 : 0 < t) (ht : t ≤ 1)
    (hr : 0 < r) :
    2 * (0 + (η * t / 2) ^ 2) <
      2 * |Real.exp (-η * (t * (η * t / 2) + r * (1 / r)) ^ 2) -
        Real.exp (-η * (r * (1 / r)) ^ 2)| := by
  have hrr : r * (1 / r) = 1 := mul_one_div_cancel (ne_of_gt hr)
  have hs : t * (η * t / 2) + r * (1 / r) = 1 + η * t ^ 2 / 2 := by
    rw [hrr]
    ring
  have hsq : (1 + η * t ^ 2 / 2) ^ 2 - 1 = η * t ^ 2 * (1 + η * t ^ 2 / 4) := by ring
  have hsq_pos : 0 ≤ (1 + η * t ^ 2 / 2) ^ 2 - 1 := by
    rw [hsq]
    positivity
  have hηs : -η * (1 + η * t ^ 2 / 2) ^ 2 ≤ -η * ((1 : ℝ) ^ 2) := by
    nlinarith [mul_nonneg hη0.le hsq_pos]
  have hexp : Real.exp (-η * (1 + η * t ^ 2 / 2) ^ 2) ≤ Real.exp (-η) := by
    have h := Real.exp_le_exp.mpr hηs
    rwa [show (-η * ((1 : ℝ) ^ 2)) = -η by norm_num] at h
  have hfac : Real.exp (-η * (1 + η * t ^ 2 / 2) ^ 2) =
      Real.exp (-η) * Real.exp (-η * ((1 + η * t ^ 2 / 2) ^ 2 - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hs, hrr, show (-η * (1 : ℝ) ^ 2) = -η by norm_num, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hexp), hfac]
  set y := η * ((1 + η * t ^ 2 / 2) ^ 2 - 1) with hy_def
  have hnegy : -η * ((1 + η * t ^ 2 / 2) ^ 2 - 1) = -y := by
    rw [hy_def]
    ring
  rw [hnegy]
  have hy : y = η ^ 2 * t ^ 2 * (1 + η * t ^ 2 / 4) := by
    rw [hy_def, hsq]
    ring
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hη2 : η ^ 2 ≤ (1 / 100 : ℝ) := by
    nlinarith [mul_nonneg hη0.le (sub_nonneg.mpr hη)]
  have ht2 : t ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have hy1 : y ≤ 1 := by
    have h1 : η ^ 2 * t ^ 2 ≤ (1 / 100 : ℝ) * 1 :=
      mul_le_mul hη2 ht2 (sq_nonneg t) (by norm_num)
    have h2 : 1 + η * t ^ 2 / 4 ≤ 41 / 40 := by
      have := mul_le_mul_of_nonneg_left ht2 hη0.le
      nlinarith
    have h3 : η ^ 2 * t ^ 2 * (1 + η * t ^ 2 / 4) ≤ (1 / 100 : ℝ) * (41 / 40) :=
      mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
    rw [hy]
    linarith
  have hupper : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div, add_comm 1 y]
    exact one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp y)
  have hlower : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have heq : 1 - 1 / (1 + y) = y / (1 + y) := by
      have hpos : (1 : ℝ) + y ≠ 0 := by linarith
      field_simp [hpos]
      ring
    linarith
  have hexpneg : 9 / 10 ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hmul : (9 / 10 : ℝ) * (y / (1 + y)) ≤ Real.exp (-η) * (1 - Real.exp (-y)) :=
    mul_le_mul hexpneg hlower (by positivity) (by linarith)
  have hdiv : y / 2 ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  have hyy : η ^ 2 * t ^ 2 ≤ y := by
    rw [hy]
    have hm : 0 ≤ η ^ 2 * t ^ 2 := by positivity
    have hn : 0 ≤ η * t ^ 2 / 4 := by positivity
    nlinarith [mul_nonneg hm hn]
  have hypos : 0 < y := by
    rw [hy]
    positivity
  have hmul2 : Real.exp (-η) - Real.exp (-η) * Real.exp (-y) =
      Real.exp (-η) * (1 - Real.exp (-y)) := by ring
  rw [hmul2]
  nlinarith [mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 9 / 10 by norm_num)]

end QatlibQuantumEntanglement.Papers.EnergyQrng19
