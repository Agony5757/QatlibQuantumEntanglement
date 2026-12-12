module

import QatlibQuantumEntanglement.Papers.AffRealign23.AffinePositivity
import QatlibQuantumEntanglement.Papers.ChoiOptimal12.ChoiMatrix
import QatlibQuantumEntanglement.Papers.ConvexAlgo09.PauliFacets
import QatlibQuantumEntanglement.Papers.MirrorWit25.QutritPair
import QatlibQuantumEntanglement.Papers.PptCost24.ChiFeasibility
import QatlibQuantumEntanglement.Papers.PptIndist17.DefinitePairing
import QatlibQuantumEntanglement.Papers.SkewProd12.CoefficientMinors
import QatlibQuantumEntanglement.Papers.WitnessInfo23.CoarseGraining

open Matrix MeasureTheory
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder InnerProductSpace

example : ¬ (ChoiOptimal12.choiMatrix 1 0 1).PosSemidef :=
  ChoiOptimal12.choiMatrix_not_posSemidef_of_lt_two (by norm_num : (1 : ℝ) < 2)

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hρ : ρ.PosSemidef) (hppt : (partialTransposeRef ρ).PosSemidef) (ht : ρ.trace = 1) :
    IsLeast {t : ℝ | ∃ S, PptCost24.ChiFeasible ρ 3 S ∧ S.trace.re = t} 1 :=
  PptCost24.chi_obj_isLeast_one_of_ppt hρ hppt ht 3

example (law : Measure (ℝ × Bool)) [IsProbabilityMeasure law] :
    WitnessInfo23.mutualInformationBits (law.map (Prod.map WitnessInfo23.witnessSign id)) ≤
      WitnessInfo23.mutualInformationBits law :=
  WitnessInfo23.sign_information_le law

example (X : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hX : PptIndist17.PptDefinite X)
    (E : Matrix ((Fin 2 → Fin 2) × (Fin 2 → Fin 3)) ((Fin 2 → Fin 2) × (Fin 2 → Fin 3)) ℂ)
    (hE : (partialTransposeRef E).PosSemidef) (hzero : (tensorPower X 2 * E).trace = 0) :
    E = 0 :=
  PptIndist17.effect_eq_zero_of_zero_pairing_tensorPower hX 2 hE hzero

example : ¬ ∃ P Q, P.PosSemidef ∧ Q.PosSemidef ∧
    MirrorWit25.secondWitness = P + partialTransposeRef Q :=
  MirrorWit25.mirrored_pair_not_decomposable.2

example (a b c : Fin 3 → ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) (hb : ∑ i, b i ^ 2 ≤ 1) (hc : ∑ i, c i ^ 2 ≤ 1) :
    ConvexAlgo09.signedPauliScore a b c true false true true false ≤ 1 :=
  ConvexAlgo09.signedPauliScore_le_one a b c true false true true false ha hb hc

example (ψ : QState (Fin 2 × Fin 3)) (hψ : ∀ i i' j j', SkewProd12.skewPairing ψ i i' j j' = 0) :
    IsProductState ψ :=
  (SkewProd12.isProductState_iff_skewPairing_eq_zero ψ).mpr hψ

example (Y : Matrix (Fin 3) (Fin 3) ℂ) (hY : Y.IsHermitian)
    {x₀ R radius : ℝ} (hx₀ : 0 ≤ x₀) (x s : EuclideanSpace ℝ (Fin 3))
    (t : EuclideanSpace ℝ (Fin 8)) (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 8))
    (hx : ‖x‖ ≤ x₀ * radius)
    (hR : Real.sqrt ((Fintype.card (Fin 3) : ℝ) - 1) * (‖t‖ + radius * ‖L‖) + radius * ‖s‖ ≤ R)
    (ht : Y.trace.re = Real.sqrt (Fintype.card (Fin 3) : ℝ) * (R * x₀ + ⟪s, x⟫_ℝ))
    (h₂ : (Y * Y).trace.re = (R * x₀ + ⟪s, x⟫_ℝ) ^ 2 + ‖x₀ • t + L x‖ ^ 2) :
    Y.PosSemidef :=
  AffRealign23.affine_output_posSemidef hY (by decide) hx₀ x s t L hx hR ht h₂
