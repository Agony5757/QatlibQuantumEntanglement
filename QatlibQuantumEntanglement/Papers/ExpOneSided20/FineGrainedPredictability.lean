module

public import QatlibQuantumEntanglement.Papers.OneSidedPure18.PureSchmidtAssemblage
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ideal fine-grained steering and mutual predictability

ArXiv:2001.10207v1, Eqs. (1)–(4), on the even real Schmidt target.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpOneSided20

open QatlibQuantumEntanglement.Papers.OneSidedPure18

/-- Unnormalized joint Born probability for the real pure Schmidt target. -/
noncomputable def probability (c s : ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  (conditioned c s u * Matrix.vecMulVec v v).trace

/-- The two equal-output events for real complementary bases. -/
noncomputable def sameOutputs (c s x y p q : ℝ) : ℝ :=
  probability c s ![x,y] ![p,q] + probability c s ![-y,x] ![-q,p]

private theorem invRoot_sq : ((Real.sqrt 2)⁻¹ : ℝ)^2 = 1/2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Both ideal conditional events in the fine-grained witness occur with
certainty whenever the two Schmidt coefficients are nonzero. -/
theorem fgsi_conditionals (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) :
    let k : ℝ := (Real.sqrt 2)⁻¹
    probability c s ![1,0] ![1,0] / (conditioned c s ![1,0]).trace = 1 ∧
    probability c s ![s,c] ![k,k] / (conditioned c s ![s,c]).trace = 1 := by
  dsimp only
  simp only [probability, joint_probability, outcome_mass]
  norm_num
  have hk := invRoot_sq
  constructor
  · exact hc
  · have hden : 0 < (c*s)^2 + (s*c)^2 := by
      have hp : c*s ≠ 0 := mul_ne_zero hc hs
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    apply (div_eq_iff hden.ne').mpr
    linear_combination (4*c^2*s^2) * hk

/-- For the ideal angles, the mutual predictability encodes the squared
concurrence of the prescribed Schmidt pair. -/
theorem predictability_concurrence (c s : ℝ) (h : c^2 + s^2 = 1) :
    let k : ℝ := (Real.sqrt 2)⁻¹
    2 * min (sameOutputs c s 1 0 1 0) (sameOutputs c s s c k k) - 1 = (2*c*s)^2 := by
  let k : ℝ := (Real.sqrt 2)⁻¹
  have hk : k^2 = 1/2 := invRoot_sq
  have hz : sameOutputs c s 1 0 1 0 = 1 := by
    simp only [sameOutputs, probability, joint_probability]
    norm_num
    exact h
  have hx : sameOutputs c s s c k k = 1/2 + 2*c^2*s^2 := by
    simp only [sameOutputs, probability, joint_probability]
    norm_num
    have hsign : c * c * k + s * s * k = k := by linear_combination k*h
    rw [hsign, hk]
    linear_combination (4*c^2*s^2)*hk
  have hbound : 1/2 + 2*c^2*s^2 ≤ 1 := by
    have hh := congrArg (fun x : ℝ => x^2) h
    nlinarith only [hh, sq_nonneg (c^2-s^2)]
  change 2 * min (sameOutputs c s 1 0 1 0) (sameOutputs c s s c k k) - 1 = _
  rw [hz, hx, min_eq_right hbound]
  ring

end QatlibQuantumEntanglement.Papers.ExpOneSided20
