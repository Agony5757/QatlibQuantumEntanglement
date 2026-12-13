module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite spin-pair phase scores

The integer and half-integer CHSH phase calculations in
arXiv:2301.09183v1, Eqs. (15)–(22).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpinChsh23

open Real

/-- The cosine score of a pair of opposite magnetic indices. -/
noncomputable def pairScore (a a' b b' : ℝ) : ℝ :=
  cos (a + b) + cos (a' + b) + cos (a + b') - cos (a' + b')

/-- The four source phases attain 2√2 in every paired block. -/
theorem pairScore_source :
    pairScore (-(π / 4)) (π / 4) 0 (π / 2) = 2 * sqrt 2 := by
  have h₀ : -(π / 4) + π / 2 = π / 4 := by ring
  have h₁ : π / 4 + π / 2 = π - π / 4 := by ring
  simp only [pairScore, add_zero, h₀, h₁, cos_neg, cos_pi_sub, cos_pi_div_four]
  ring

/-- Integer spin has one unpaired index, contributing the classical
value two in addition to the positive magnetic pairs. -/
noncomputable def integerScore (j : ℕ) (s : Fin j → ℝ) : ℝ :=
  (2 + 2 * ∑ i, s i) / (2 * (j : ℝ) + 1)

/-- At the source phases, the finite integer-spin score is the
weighted mixture of the classical central block and the phase pairs. -/
theorem integerScore_at_source (j : ℕ) :
    integerScore j (fun _ => pairScore (-(π / 4)) (π / 4) 0 (π / 2)) =
      (2 + 2 * (j : ℝ) * (2 * sqrt 2)) / (2 * (j : ℝ) + 1) := by
  simp only [integerScore, pairScore_source, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  ring

/-- Every positive integer spin in this strategy strictly violates the
classical bound and remains strictly below the Tsirelson value. -/
theorem integerScore_strict (j : ℕ) (hj : 0 < j) :
    let s := integerScore j (fun _ => pairScore (-(π / 4)) (π / 4) 0 (π / 2))
    2 < s ∧ s < 2 * sqrt 2 := by
  dsimp only
  rw [integerScore_at_source]
  have hd : 0 < 2 * (j : ℝ) + 1 := by positivity
  have hJ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hs : 1 < sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith only [mul_pos hJ (sub_pos.mpr hs)]
  · apply (div_lt_iff₀ hd).2
    linarith

open Filter
open scoped Topology

/-- The selected integer-spin score approaches the Tsirelson value as
the number of magnetic pairs grows. -/
theorem integerScore_tendsto :
    Tendsto (fun j : ℕ => integerScore j (fun _ => pairScore (-(π / 4)) (π / 4) 0 (π / 2)))
      atTop (𝓝 (2 * sqrt 2)) := by
  let t := 2 * sqrt 2
  have hd : Tendsto (fun j : ℕ => 2 * (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hInv := tendsto_inv_atTop_zero.comp hd
  have hConst : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hLim : Tendsto (fun j : ℕ => t - (t - 2) * (2 * (j : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa only [Function.comp_apply, mul_zero, sub_zero] using hConst.sub (hInv.const_mul (t - 2))
  apply hLim.congr
  intro j
  rw [integerScore_at_source]
  change t - (t - 2) * (2 * (j : ℝ) + 1)⁻¹ = (2 + 2 * (j : ℝ) * t) / (2 * (j : ℝ) + 1)
  have hd' : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Half-integer spin has only magnetic pairs, and its common
singlet sign changes the sign of the expectation. -/
noncomputable def halfIntegerScore (n : ℕ) (s : Fin (n + 1) → ℝ) : ℝ :=
  -(∑ i, s i) / (n + 1 : ℕ)

/-- The half-integer phase strategy attains the exact magnitude
2√2 at every nonzero number of pairs. -/
theorem halfIntegerScore_at_source (n : ℕ) :
    halfIntegerScore n (fun _ => pairScore (-(π / 4)) (π / 4) 0 (π / 2)) = -(2 * sqrt 2) := by
  simp only [halfIntegerScore, pairScore_source, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end QatlibQuantumEntanglement.Papers.SpinChsh23
