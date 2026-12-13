module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The actual ideal tilted CHSH score for a real Schmidt pair

ArXiv:1803.10961v1, Eqs. (3)–(5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpTilt18

open Matrix
open scoped Kronecker

/-- The two real Pauli directions used in the ideal test. -/
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]

/-- The real Pauli flip paired with the computational direction. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

/-- The real two-qubit Schmidt amplitude vector. -/
noncomputable def target (a b : ℝ) (i : Fin 2 × Fin 2) : ℝ :=
  if i = (0,0) then a else if i = (1,1) then b else 0

/-- Combining Bob's sum and difference settings gives this operator. -/
noncomputable def idealOperator (α c s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  α • (Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) + (2*c) • (Z ⊗ₖ Z) + (2*s) • (X ⊗ₖ X)

/-- The actual trace on the ideal Schmidt state gives its scalar score. -/
theorem ideal_score (α c s a b : ℝ) :
    (Matrix.vecMulVec (target a b) (target a b) * idealOperator α c s).trace =
      α * (a ^ 2 - b ^ 2) + 2*c*(a ^ 2 + b ^ 2) + 4*s*a*b := by
  norm_num [target, idealOperator, Z, X, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  ring

/-- The normalized ideal angle and tilt give the claimed square-root value. -/
theorem normalized_score (a b : ℝ) (h : a^2+b^2 = 1) :
    let t := 2*a*b
    let r := a^2-b^2
    let d := Real.sqrt (1+t^2)
    let α := 2*r/d
    (Matrix.vecMulVec (target a b) (target a b) * idealOperator α (1/d) (t/d)).trace =
      Real.sqrt (8 + 2*α^2) := by
  let t := 2*a*b
  let r := a^2-b^2
  let d := Real.sqrt (1+t^2)
  let α := 2*r/d
  have hrt : r^2+t^2=1 := by
    dsimp [r,t]
    linear_combination (a^2+b^2+1)*h
  have hd₀ : 0 < d := Real.sqrt_pos.mpr (by linarith only [sq_nonneg t])
  have hd₂ : d^2=1+t^2 := Real.sq_sqrt (by linarith only [sq_nonneg t])
  have he : α*r + 2*(1/d) + 2*(t/d)*t = 4/d := by
    dsimp [α]
    field_simp
    nlinarith only [hrt]
  have hrad : (4/d)^2 = 8+2*α^2 := by
    dsimp [α]
    field_simp
    nlinarith only [hrt, hd₂]
  have hs : 4 / d = Real.sqrt (8 + 2*α^2) := by
    rw [← hrad, Real.sqrt_sq (div_nonneg (by norm_num) hd₀.le)]
  change (Matrix.vecMulVec (target a b) (target a b) * idealOperator α (1/d) (t/d)).trace = _
  rw [ideal_score, h, mul_one]
  have ht : 4*(t/d)*a*b = 2*(t/d)*t := by dsimp [t]; ring
  rw [ht]
  exact he.trans hs

end QatlibQuantumEntanglement.Papers.ExpTilt18
