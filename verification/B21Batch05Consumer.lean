module

import QatlibQuantumEntanglement.Papers.EdgeWitness00.KernelWitness
import QatlibQuantumEntanglement.Papers.LimitedPauli19.TwoQubit
import QatlibQuantumEntanglement.Papers.MubDiagonal08.PairProjection
import QatlibQuantumEntanglement.Papers.MultiUpb22.ComplementState
import QatlibQuantumEntanglement.Papers.StabilizerNpt22.LocalPhase
import QatlibQuantumEntanglement.Papers.WernerPopescu17.NoisyGhz
import QatlibQuantumEntanglement.Papers.WitSpectrum25.ZeroBlocks
import QatlibQuantumEntanglement.Papers.XYWitness22.NearestNeighbor
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example (a b : Fin 3 → Fin 2 → ℂ)
    (h : (MultiUpb22.productColumns a b)ᴴ * MultiUpb22.productColumns a b = 1) :
    (MultiUpb22.complementState a b).trace = 1 ∧
      (partialTransposeRef (MultiUpb22.complementState a b)).PosSemidef :=
  (MultiUpb22.complementState_ppt_density a b h (by decide)).2

example (δ P Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hδ : δ.PosSemidef) (hΓ : (partialTransposeRef δ).PosSemidef) (ht : δ.trace = 1)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPδ : P * δ = 0) (hQδ : Q * partialTransposeRef δ = 0)
    (hker : ∀ a b : EuclideanSpace ℂ (Fin 3), ‖a‖ = 1 → ‖b‖ = 1 →
      P *ᵥ prodVec (WithLp.ofLp a) (WithLp.ofLp b) ≠ 0 ∨
      Q *ᵥ prodVec (star (WithLp.ofLp a)) (WithLp.ofLp b) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ¬∃ P' Q' : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, P'.PosSemidef ∧ Q'.PosSemidef ∧
        P + partialTransposeRef Q - (ε : ℂ) • 1 = P' + partialTransposeRef Q' := by
  obtain ⟨ε, hε, _, _, hnon⟩ :=
    EdgeWitness00.exists_nondecomposable_identity_shift_witness hδ hΓ ht hP hQ hPδ hQδ hker
  exact ⟨ε, hε, hnon⟩

example :
    ¬ (partialTransposeRef (WernerPopescu17.noisyGhz (Function.Embedding.refl (Fin 2))
      (1 / 2))).PosSemidef := by
  intro h
  have hle := WernerPopescu17.weight_le_of_ppt (Function.Embedding.refl (Fin 2))
    (1 / 2) (i := 0) (j := 1) (by decide) h
  norm_num at hle

example : ¬ (partialTransposeRef (XYWitness22.twoSiteMatrix (1 / 2) 0 (1 / 2) (1 / 2) 0)).PosSemidef :=
  XYWitness22.not_ppt_of_even_coherence _ _ _ _ _ (by norm_num)

example (P Q R S : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (hR : Rᴴ * R = 1) (hS : Sᴴ * S = 1)
    (hAnti : P * Q = (-1 : ℂ) • (Q * P))
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ht : ρ.trace = 1)
    (hp : (P ⊗ₖ R) * ρ = ρ) (hq : (Q ⊗ₖ S) * ρ = ρ) :
    ¬ (partialTransposeRef ρ).PosSemidef :=
  StabilizerNpt22.not_ppt_of_locally_noncommuting_stabilizers
    hP hQ hR hS (by norm_num) hAnti ht hp hq

example : (singletWitness * LimitedPauli19.isotropic (2 / 5)).trace.re < 0 ∧
    ¬ (singletWitness * LimitedPauli19.printedIsotropic (2 / 5)).trace.re < 0 := by
  rw [LimitedPauli19.isotropic_detected_iff, LimitedPauli19.printedIsotropic_detected_iff]
  norm_num

example (W : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (hW : W.IsHermitian)
    (hpos : ∀ a : Fin 3 → ℂ, ∀ b : Fin 2 → ℂ,
      0 ≤ (star (prodVec a b) ⬝ᵥ (W *ᵥ prodVec a b)).re)
    (h0 : block W 1 1 = 0) : block W 1 2 = 0 :=
  (WitSpectrum25.row_column_blocks_eq_zero hW hpos h0 2).1

example :
    ∃ w : (Bool × Bool) → Bool → ℝ, (∀ p s, 0 ≤ w p s) ∧ (∑ p, ∑ s, w p s) = 1 ∧
      MubDiagonal08.AllPartialTransposesPositive (MubDiagonal08.diagonalState w) ∧
      w (false, false) false = 1 / 4 ∧ w (false, false) true = 0 :=
  (MubDiagonal08.exists_ppt_completion_iff (1 / 4) 0).mpr (by norm_num)
