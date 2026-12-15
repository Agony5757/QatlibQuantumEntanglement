module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.PPTSubtraction
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The decomposable qutrit witness and its negative principal minor

Chruściński and Sarbicki, arXiv:1309.2883v2, Eqs. (5)–(7) and Proposition 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpaDecomp13

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

abbrev PairedQutrit := Fin 3 × Fin 3

private def v10 (ω : ℂ) (p : PairedQutrit) : ℂ :=
  if p = (0,0) then 1 else if p = (1,1) then ω else if p = (2,2) then star ω else 0

private def v20 (ω : ℂ) (p : PairedQutrit) : ℂ :=
  if p = (0,0) then 1 else if p = (1,1) then star ω else if p = (2,2) then ω else 0

private def v11 (ω : ℂ) (p : PairedQutrit) : ℂ :=
  if p = (0,2) then star ω else if p = (1,0) then 1 else if p = (2,1) then ω else 0

/-- Three times the Bell-diagonal operator in Eq. (6). Each ket is
left unnormalized, absorbing that factor of three. -/
noncomputable def scaledBellOperator (γ : ℝ) (ω : ℂ) : Matrix PairedQutrit PairedQutrit ℂ :=
  (((1 - γ) / 2 : ℝ) : ℂ) • pureState (fun p => if p = (0,0) then 1 else
    if p = (1,1) then ω else if p = (2,2) then star ω else 0) +
  (((1 - γ) / 2 : ℝ) : ℂ) • pureState (fun p => if p = (0,0) then 1 else
    if p = (1,1) then star ω else if p = (2,2) then ω else 0) +
  (γ : ℂ) • pureState (fun p => if p = (0,2) then star ω else
    if p = (1,0) then 1 else if p = (2,1) then ω else 0)

/-- The unnormalized decomposable witness from Eq. (5). -/
noncomputable def witness (γ : ℝ) (ω : ℂ) : Matrix PairedQutrit PairedQutrit ℂ :=
  partialTransposeRef (scaledBellOperator γ ω)

/-- The Bell-diagonal component is positive for the entire source interval. -/
theorem scaledBellOperator_posSemidef (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ω : ℂ) :
    (scaledBellOperator γ ω).PosSemidef := by
  have hw : 0 ≤ (((1 - γ) / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
  have hγ : 0 ≤ (γ : ℂ) := Complex.zero_le_real.mpr h0
  exact (((Matrix.posSemidef_vecMulVec_self_star (v10 ω)).smul hw).add
    ((Matrix.posSemidef_vecMulVec_self_star (v20 ω)).smul hw)).add
    ((Matrix.posSemidef_vecMulVec_self_star (v11 ω)).smul hγ)

/-- The qutrit subspace coordinates used to see negativity in Eq. (7). -/
def principalLabels : Fin 3 → PairedQutrit := ![(0,0), (2,1), (1,2)]

/-- The explicit minor for a unit phase with real part −1/2. -/
theorem witness_principal_minor (γ : ℝ) (ω : ℂ) (hω : ω * star ω = 1)
    (hreal : ω + star ω = -1) :
    (witness γ ω).submatrix principalLabels principalLabels =
    !![(1 - γ : ℂ), 0, ω * γ; 0, (γ : ℂ), -(1 - γ) / 2;
      star ω * γ, -(1 - γ) / 2, 0] := by
  have hcomm : star ω * ω = 1 := (mul_comm _ _).trans hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witness, scaledBellOperator, principalLabels, partialTransposeRef_apply,
      pureState, Matrix.vecMulVec_apply, Prod.mk.injEq, hω, hcomm, Complex.ofReal_sub, Complex.ofReal_div]
  all_goals
    have hsq : ω ^ 2 + star ω ^ 2 = -1 := by
      linear_combination (norm := ring_nf) (ω + star ω - 1) * hreal - 2 * hω
    try simp only [starRingEnd_apply]
    first
    | (ring; done)
    | (linear_combination (norm := ring_nf) (1 - (γ : ℂ)) * hreal / 2; done)
    | (linear_combination (norm := ring_nf) (γ : ℂ) * hω; done)
    | linear_combination (norm := ring_nf) (1 - (γ : ℂ)) * hsq / 2

/-- The principal determinant in Eq. (7) is the negative of
the sum of two nonnegative cubes at the source's parameter values. -/
theorem witness_principal_det (γ : ℝ) (ω : ℂ) (hω : ω * star ω = 1)
    (hreal : ω + star ω = -1) :
    ((witness γ ω).submatrix principalLabels principalLabels).det =
      ((-((1 - γ) ^ 3 / 4 + γ ^ 3) : ℝ) : ℂ) := by
  rw [witness_principal_minor γ ω hω hreal, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  norm_num
  rw [starRingEnd_apply]
  linear_combination (norm := ring_nf) -((γ : ℂ) ^ 3) * hω

/-- The principal determinant is strictly negative for 0 < γ < 1,
certifying that W is not positive semidefinite. -/
theorem witness_not_posSemidef (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1)
    (ω : ℂ) (hω : ω * star ω = 1) (hreal : ω + star ω = -1) :
    ¬ (witness γ ω).PosSemidef := by
  intro hpos
  have hd := (hpos.submatrix principalLabels).det_nonneg
  rw [witness_principal_det γ ω hω hreal, Complex.zero_le_real] at hd
  have hδ : 0 < 1 - γ := sub_pos.mpr h1
  have hh : 0 < (1 - γ) ^ 3 / 4 + γ ^ 3 := by positivity
  linarith

/-- The partial transpose of the source's positive Bell mixture is
nonnegative on product kets throughout the given parameter interval. -/
theorem witness_product_nonnegative (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ω : ℂ)
    (x y : Fin 3 → ℂ) :
    0 ≤ star (prodVec x y) ⬝ᵥ (witness γ ω *ᵥ prodVec x y) := by
  have hpair := trace_mul_partialTranspose (scaledBellOperator γ ω) (pureState (prodVec (star x) y))
  rw [partialTransposeRef_pureState_prodVec, star_star] at hpair
  have hp := trace_mul_posSemidef_nonneg (scaledBellOperator_posSemidef γ h0 h1 ω)
    (Matrix.posSemidef_vecMulVec_self_star (prodVec (star x) y))
  change 0 ≤ (scaledBellOperator γ ω * pureState (prodVec (star x) y)).trace at hp
  rw [← hpair, pureState, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hp
  exact hp

/-- The partial transpose of the structural approximation is already
positive on the full source weight interval. This is the PPT-side
condition before testing positivity of the original approximation. -/
theorem structuralApproximation_partialTranspose_posSemidef
    (γ p : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ℂ) :
    (partialTransposeRef ((p : ℂ) • witness γ ω +
      (((1 - p) / 9 : ℝ) : ℂ) • (1 : Matrix PairedQutrit PairedQutrit ℂ))).PosSemidef := by
  have hptOne : partialTransposeRef (1 : Matrix PairedQutrit PairedQutrit ℂ) = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Matrix.one_apply, Prod.mk.injEq, eq_comm (a := c)]
  change ((p : ℂ) • partialTransposeRef (partialTransposeRef (scaledBellOperator γ ω)) +
    (((1 - p) / 9 : ℝ) : ℂ) • partialTransposeRef (1 : Matrix PairedQutrit PairedQutrit ℂ)).PosSemidef
  rw [partialTransposeRef_involutive, hptOne]
  exact ((scaledBellOperator_posSemidef γ hγ0 hγ1 ω).smul (Complex.zero_le_real.mpr hp0)).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg (sub_nonneg.mpr hp1) (by norm_num))))

end QatlibQuantumEntanglement.Papers.SpaDecomp13
