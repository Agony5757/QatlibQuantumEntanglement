module

public import QatlibQuantumEntanglement.Papers.OneSidedPure18.PureSchmidtAssemblage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The ideal joint law of the tested polarization apparatus

ArXiv:quant-ph/0307205v3, §I, for two real angle choices and their binary outputs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ApparatusSelf03

open QatlibQuantumEntanglement.Papers.OneSidedPure18

/-- The local polarization vectors in the chosen orthogonal basis. -/
noncomputable def basis (α : ℝ) (b : Bool) : Fin 2 → ℝ :=
  if b then ![-Real.sin α, Real.cos α] else ![Real.cos α, Real.sin α]

/-- The joint Born event on the ideal even Bell pair. -/
noncomputable def joint (α β : ℝ) (a b : Bool) : ℝ :=
  let k := (Real.sqrt 2)⁻¹
  (conditioned k k (basis α a) * Matrix.vecMulVec (basis β b) (basis β b)).trace

private theorem invRoot_sq : ((Real.sqrt 2)⁻¹ : ℝ)^2 = 1/2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The joint table has half the squared cosine for equal outcomes and
half the squared sine for unequal outcomes. -/
theorem joint_eq (α β : ℝ) (a b : Bool) :
    joint α β a b =
    if a = b then Real.cos (α - β)^2 / 2 else Real.sin (α - β)^2 / 2 := by
  unfold joint
  rw [joint_probability]
  have hk := invRoot_sq
  rw [Real.cos_sub, Real.sin_sub]
  cases a <;> cases b <;> norm_num [basis] <;>
    first
    | linear_combination (Real.cos α * Real.cos β + Real.sin α * Real.sin β)^2 * hk
    | linear_combination (Real.sin α * Real.cos β - Real.cos α * Real.sin β)^2 * hk

/-- The local single-outcome marginal is one half at all apparatus angles. -/
theorem alice_marginal (α β : ℝ) (a : Bool) :
    joint α β a false + joint α β a true = 1 / 2 := by
  rw [joint_eq, joint_eq]
  have h := Real.sin_sq_add_cos_sq (α - β)
  cases a <;> norm_num <;> linarith only [h]

end QatlibQuantumEntanglement.Papers.ApparatusSelf03
