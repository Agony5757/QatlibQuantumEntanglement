module

import QatlibQuantumEntanglement.Papers.ConstRobust19.WeightedEprTable
import QatlibQuantumEntanglement.Papers.ContextMatter25.CssOverlapPhase
import QatlibQuantumEntanglement.Papers.GenuineNet21.SwappedEndpointCorrelations
import QatlibQuantumEntanglement.Papers.RobustSinglet12.SingletSwapBranches
import QatlibQuantumEntanglement.Papers.SatwapSelf19.SatwapModeMixing
import QatlibQuantumEntanglement.Papers.SingleKcbs22.SingleKcbsProjectors
import QatlibQuantumEntanglement.Papers.SteeringPure21.SteeringFourierDiagonal
import QatlibQuantumEntanglement.Papers.UnivScheme23.MaxEntConditionedEffect

open Matrix QatlibQuantumEntanglement.Papers
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped Kronecker

example (μ : ℝ) (a b x y : Bool) :
    ConstRobust19.probability μ a b x y = (1 + ConstRobust19.sign a *
      ConstRobust19.sign b *
      (if x then ConstRobust19.sign y * Real.sin μ else Real.cos μ)) / 4 :=
  ConstRobust19.probability_eq μ a b x y

example (i : Fin 5) :
    SingleKcbs22.projector i * SingleKcbs22.projector (i+1) = 0 :=
  SingleKcbs22.neighboring_projectors_orthogonal i

example (X Z : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ * X = 1) (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) :
    (∑ n, (RobustSinglet12.branch X Z n)ᴴ * RobustSinglet12.branch X Z n) = 1 :=
  RobustSinglet12.branch_complete X Z hX hZ hZZ

example (a b : Fin 4 → Bool) (h : ∃ k, ContextMatter25.overlap a b = 2*k) :
    ContextMatter25.tensorPhase a b = (-1 : ℂ) ^ (ContextMatter25.overlap a b / 2) :=
  ContextMatter25.even_phase_sign a b h

example (M E : Matrix (Fin 3) (Fin 3) ℂ) :
    (maximallyEntangledProjector * (M ⊗ₖ E)).trace =
      (M * UnivScheme23.conditioned E).trace :=
  UnivScheme23.conditioned_born M E

example (α : ZMod 3 → ℂ) (γ : ℂ) (i : ZMod 3) :
    (∑ k, SteeringPure21.delta α γ k * ZMod.stdAddChar (k*i)) =
      -γ * SteeringPure21.ratios α i :=
  SteeringPure21.delta_fourier_diagonal α γ i

example (t : ℝ) (B : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ j, (MaxEntMub18.mixed (SatwapSelf19.mixing t) B j)ᴴ *
      MaxEntMub18.mixed (SatwapSelf19.mixing t) B j) = ∑ k, (B k)ᴴ * B k :=
  SatwapSelf19.satwap_gram t B

example (b₁ b₂ x z : Bool) :
    (pureState (GenuineNet21.bell b₁ b₂) *
      (GenuineNet21.detector x ⊗ₖ GenuineNet21.detector z)).trace.re =
      if (x == z) = (b₁ == b₂) then (if b₁ then -1 else 1) else 0 :=
  GenuineNet21.conditional_score b₁ b₂ x z
