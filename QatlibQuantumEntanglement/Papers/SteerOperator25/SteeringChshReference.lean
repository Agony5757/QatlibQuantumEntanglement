module

public import QatlibQuantumEntanglement.Papers.OneSidedPure18.PureSchmidtAssemblage
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The CHSH reference assemblage as a trace functional

ArXiv:2509.15699v1, Eq. (10) and the adjacent reference strategy.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SteerOperator25

open Matrix
open QatlibQuantumEntanglement.Papers.OneSidedPure18

/-- The signed four-element assemblage score of Eq. (10). -/
noncomputable def steeringScore (B₀ B₁ Z₀ Z₁ X₀ X₁ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((B₀ + B₁) * Z₀ - (B₀ + B₁) * Z₁ +
    (B₀ - B₁) * X₀ - (B₀ - B₁) * X₁).trace

/-- Pauli Z in real qubit coordinates. -/
def Z : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]

/-- Pauli X in real qubit coordinates. -/
def X : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

private theorem inverseRootSquare : ((Real.sqrt 2)⁻¹ : ℝ)^2 = 1/2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The actual pure conditional states of the even Bell pair give the
reference CHSH assemblage value for the two Bob weights. -/
theorem ideal_reference_score (c s : ℝ) :
    let k : ℝ := (Real.sqrt 2)⁻¹
    steeringScore (c • Z + s • X) (c • Z - s • X)
      (conditioned k k ![1,0]) (conditioned k k ![0,1])
      (conditioned k k ![k,k]) (conditioned k k ![-k,k]) = 2 * (c+s) := by
  let k : ℝ := (Real.sqrt 2)⁻¹
  have hk : k*k = 1/2 := by simpa only [pow_two] using inverseRootSquare
  have hz : conditioned k k ![1,0] - conditioned k k ![0,1] = (1/2 : ℝ) • Z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [conditioned, postAmplitude, Z, Matrix.vecMulVec_apply, hk]
  have hx : conditioned k k ![k,k] - conditioned k k ![-k,k] = (1/2 : ℝ) • X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [conditioned, postAmplitude, X, Matrix.vecMulVec_apply, hk]
  change steeringScore _ _ (conditioned k k ![1,0]) (conditioned k k ![0,1])
    (conditioned k k ![k,k]) (conditioned k k ![-k,k]) = _
  unfold steeringScore
  rw [add_sub_assoc, ← Matrix.mul_sub, ← Matrix.mul_sub, hz, hx]
  simp [Z, X, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Equal positive Bob weights give the ideal reference value. -/
theorem ideal_reference_optimum :
    let k : ℝ := (Real.sqrt 2)⁻¹
    steeringScore (k • Z + k • X) (k • Z - k • X)
      (conditioned k k ![1,0]) (conditioned k k ![0,1])
      (conditioned k k ![k,k]) (conditioned k k ![-k,k]) = 2 * Real.sqrt 2 := by
  dsimp only
  rw [ideal_reference_score]
  have htwo := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hpos := Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))
  field_simp
  nlinarith

end QatlibQuantumEntanglement.Papers.SteerOperator25
