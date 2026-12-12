module

import QatlibQuantumEntanglement.Papers.GaussGme24.CovarianceBoundary
import QatlibQuantumEntanglement.Papers.MultiSep14.ProductTensorBound
import QatlibQuantumEntanglement.Papers.OptimalData21.FiniteLogPartition
import QatlibQuantumEntanglement.Papers.PptBell99.PptChsh
import QatlibQuantumEntanglement.Papers.QutritInert22.SchmidtPairInertia
import QatlibQuantumEntanglement.Papers.SmallWitness25.ProjectedOperator
import QatlibQuantumEntanglement.Papers.SpaDecomp13.CounterexampleMinor

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

example (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ v : Fin 3 → (Fin 3 × Fin 3 → ℂ), LinearIndependent ℂ v ∧
      ∀ i, ∃ e : ℝ, e < 0 ∧ partialTransposeRef (pureState (QutritInert22.schmidt s)) *ᵥ v i =
        (e : ℂ) • v i :=
  QutritInert22.qutrit_three_independent_negative_eigenvectors s hs

example (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1)
    (ω : ℂ) (hω : ω * star ω = 1) (hr : ω + star ω = -1) :
    ¬ (SpaDecomp13.witness γ ω).PosSemidef :=
  SpaDecomp13.witness_not_posSemidef γ h0 h1 ω hω hr

example {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A * B).trace = 0) : A * B = 0 :=
  (GaussGme24.trace_mul_eq_zero_iff_mul_eq_zero hA hB).mp h

example (A A' B B' : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (hAA : A * A = 1) (hAA' : A' * A' = 1) (hBB : B * B = 1) (hBB' : B' * B' = 1)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (hppt : (partialTransposeRef ρ).PosSemidef) (ht : ρ.trace = 1) :
    |(ρ * PptBell99.chsh A A' B B').trace.re| ≤ 2 :=
  PptBell99.chsh_ppt_bound A A' B B' hA hA' hB hB' hAA hAA' hBB hBB' ρ hρ hppt ht

example (M : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * (MultiSep14.length x * MultiSep14.length y) :=
  MultiSep14.abs_pairing_rankOne_le M x y

example {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian)
    (ht : 0 ≤ X.trace.re) (hd : 0 ≤ X.det.re) : X.PosSemidef :=
  (SmallWitness25.qubit_posSemidef_iff_trace_det hX).mpr ⟨ht, hd⟩

example (E F : Fin 3 → ℝ) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun t => OptimalData21.logPartition E F t - t * d) :=
  OptimalData21.finite_inference_cost_convex E F d
