module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic bound-entanglement witnesses and dephasing endpoints

ArXiv:quant-ph/0701093v1, Eqs. (17)–(29) and (40)–(43).
Here f denotes a modulus |Fk|; dynamical revival and numerical UPB claims remain separate.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundDecoh07

/-- One of the three maxima in Eq. (19). -/
noncomputable def negativityTerm (a f : ℝ) : ℝ :=
  max (Real.sqrt ((2 * a - 5) ^ 2 + 16 * f ^ 2) - 5) 0

/-- Eq. (19), with the common factor 1/42. -/
noncomputable def negativity (a f1 f2 f3 : ℝ) : ℝ :=
  (1 / 42) * (negativityTerm a f1 + negativityTerm a f2 + negativityTerm a f3)

/-- In the bound-entangled parameter window, every unit-bounded factor gives zero N. -/
theorem negativityTerm_zero {a f : ℝ}
    (ha3 : 3 < a) (ha4 : a ≤ 4) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    negativityTerm a f = 0 := by
  have ha : (2 * a - 5) ^ 2 ≤ 9 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1) (by linarith : 0 ≤ 4 - a)]
  have hf : f ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hf0 (by linarith : 0 ≤ 1 - f)]
  have hr : (2 * a - 5) ^ 2 + 16 * f ^ 2 ≤ 25 := by nlinarith
  have hr0 : 0 ≤ (2 * a - 5) ^ 2 + 16 * f ^ 2 := by positivity
  have hs := Real.sq_sqrt hr0
  have hsqrt : Real.sqrt ((2 * a - 5) ^ 2 + 16 * f ^ 2) ≤ 5 := by
    by_contra! h
    have hsquare := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 5) h
    nlinarith
  exact max_eq_right (by linarith)

theorem negativity_zero {a f1 f2 f3 : ℝ}
    (ha3 : 3 < a) (ha4 : a ≤ 4)
    (hf10 : 0 ≤ f1) (hf11 : f1 ≤ 1) (hf20 : 0 ≤ f2) (hf21 : f2 ≤ 1)
    (hf30 : 0 ≤ f3) (hf31 : f3 ≤ 1) : negativity a f1 f2 f3 = 0 := by
  unfold negativity
  rw [negativityTerm_zero ha3 ha4 hf10 hf11,
    negativityTerm_zero ha3 ha4 hf20 hf21, negativityTerm_zero ha3 ha4 hf30 hf31]
  norm_num

/-- Eq. (17), the realignment witness for the three decoherence factors. -/
noncomputable def witness (a f1 f2 f3 : ℝ) : ℝ :=
  (2 / 21) * max (Real.sqrt (3 * a ^ 2 - 15 * a + 19) +
    2 * (|f1| + |f2| + |f3|) - 7) 0

/-- Eq. (25), using |F1|=|F2|=f and |F3|=f⁴ at a=4. -/
noncomputable def simplifiedWitness (f : ℝ) : ℝ :=
  (2 / 21) * max (2 * (2 * f + f ^ 4) + Real.sqrt 7 - 7) 0

theorem witness_a4_eq_simplified {f : ℝ} (hf : 0 ≤ f) :
    witness 4 f f (f ^ 4) = simplifiedWitness f := by
  unfold witness simplifiedWitness
  rw [abs_of_nonneg hf, abs_of_nonneg (pow_nonneg hf 4)]
  norm_num
  ring_nf

theorem one_lt_sqrt_seven : 1 < Real.sqrt 7 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  by_contra! h
  have hsquare := mul_self_le_mul_self (Real.sqrt_nonneg 7) h
  nlinarith

theorem sqrt_seven_lt_seven : Real.sqrt 7 < 7 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  by_contra! h
  have hsquare := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7) h
  nlinarith

/-- At unit decoherence factors the a=4 witness is strictly positive. -/
theorem simplifiedWitness_initial_pos : 0 < simplifiedWitness 1 := by
  unfold simplifiedWitness
  have hpos : 0 < 2 * (2 * (1 : ℝ) + 1 ^ 4) + Real.sqrt 7 - 7 := by
    nlinarith [one_lt_sqrt_seven]
  rw [max_eq_left hpos.le]
  positivity

/-- Complete decoherence makes the a=4 witness vanish. -/
theorem simplifiedWitness_complete_zero : simplifiedWitness 0 = 0 := by
  unfold simplifiedWitness
  norm_num

/-- Eq. (40): one spin-environment factor with s=sin(gtω), c=cosh(βω). -/
noncomputable def spinFactor (s c : ℝ) : ℝ := 1 - s ^ 2 / c ^ 2

theorem spinFactor_bounds {s c : ℝ} (hs : s ^ 2 ≤ 1) (hc : 1 ≤ c) :
    0 ≤ spinFactor s c ∧ spinFactor s c ≤ 1 := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 ≤ c ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ c - 1) (by linarith : 0 ≤ c + 1)]
  have hden : 0 < c ^ 2 := by positivity
  have hr0 : 0 ≤ s ^ 2 / c ^ 2 := div_nonneg (sq_nonneg s) hden.le
  have hr1 : s ^ 2 / c ^ 2 ≤ 1 := (div_le_one hden).mpr (by linarith)
  constructor <;> dsimp [spinFactor] <;> linarith

theorem spinFactor_at_zero : spinFactor 0 1 = 1 := by
  norm_num [spinFactor]

end QatlibQuantumEntanglement.Papers.BoundDecoh07
