module

import QatlibQuantumEntanglement.Papers.ConstantSize23.MaxEntTraceReference
import QatlibQuantumEntanglement.Papers.MajoranaBell25.JordanWignerStep
import QatlibQuantumEntanglement.Papers.NsBoundary22.FinitePrBoxes
import QatlibQuantumEntanglement.Papers.PovmSelf18.TetrahedralQubitPovm
import QatlibQuantumEntanglement.Papers.QubitGraph18.GraphPhaseStabilizer
import QatlibQuantumEntanglement.Papers.RgBell25.BornConnector
import QatlibQuantumEntanglement.Papers.SelfReview19.IsometricBornInvariance
import QatlibQuantumEntanglement.Papers.SimpleQudit26.QuditBellSos

open Matrix QatlibQuantumEntanglement.Papers
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped Kronecker

example (a b c d : ℂ) (A₀ A₁ B₀ B₁ : Matrix (Fin 3) (Fin 3) ℂ)
    (hA₀ : A₀ᴴ*A₀=1 ∧ A₀*A₀ᴴ=1) (hA₁ : A₁ᴴ*A₁=1 ∧ A₁*A₁ᴴ=1)
    (hB₀ : B₀ᴴ*B₀=1 ∧ B₀*B₀ᴴ=1) (hB₁ : B₁ᴴ*B₁=1 ∧ B₁*B₁ᴴ=1)
    (hc : a * star b + c * star d = 0) :
    let T₀ := A₀ ⊗ₖ SimpleQudit26.mixed a b B₀ B₁
    let T₁ := A₁ ⊗ₖ SimpleQudit26.mixed c d B₀ B₁
    let L₀ := 1 - T₀
    let L₁ := 1 - T₁
    (T₀ + T₀ᴴ) + (T₁ + T₁ᴴ) =
      (2 + (star a * a + star b * b + star c * c + star d * d)) • 1 -
        (1 / 2 : ℂ) • ((L₀ᴴ*L₀ + L₀*L₀ᴴ) + (L₁ᴴ*L₁ + L₁*L₁ᴴ)) :=
  SimpleQudit26.bell_sos a b c d A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hc

example (B₀ B₁ : Matrix (Fin 3) (Fin 3) ℂ)
    (h₀ : B₀ᴴ * B₀ = 1) (h₁ : B₁ᴴ * B₁ = 1) :
    let X := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
      ((SimpleQudit26.mixed 1 0 B₀ B₁)ᴴ * SimpleQudit26.mixed 1 0 B₀ B₁ +
        (SimpleQudit26.mixed 0 1 B₀ B₁)ᴴ * SimpleQudit26.mixed 0 1 B₀ B₁)
    X + X ≠ (2 : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :=
  SimpleQudit26.printed_cross_terms_counterexample B₀ B₁ h₀ h₁

example (U : Matrix (Fin 3) (Fin 2) ℂ) (ρ E : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) :
    ((U * ρ * Uᴴ) * (U * E * Uᴴ)).trace = (ρ * E).trace :=
  SelfReview19.trace_isometric_embedding U ρ E hU

example (c : Bool → ℂ) (M : Bool → Matrix (Fin 2) (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((RgBell25.connectorRow c M ⊗ₖ N) * ρ).trace =
      ∑ s, c s * (((M s ⊗ₖ N) * ρ).trace) :=
  RgBell25.born_connector c M N ρ

example : (∑ i, PovmSelf18.effect i) = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  PovmSelf18.resolution_identity

example (A B : Matrix (Fin 2) (Fin 2) ℂ) (h : A * B = -(B * A)) :
    (MajoranaBell25.pauliY ⊗ₖ A) * (MajoranaBell25.pauliY ⊗ₖ B) =
       -((MajoranaBell25.pauliY ⊗ₖ B) * (MajoranaBell25.pauliY ⊗ₖ A)) :=
  MajoranaBell25.extend_anticommutation A B h

example (A B : Bool → Bool) :
    ¬ (∀ x y, (A x ^^ B y) = NsBoundary22.target false false true x y) :=
  NsBoundary22.support_not_local false false true A B

example (edges : Finset (Fin 2)) (s t : Fin 2 → Fin 3)
    (h : ∀ e ∈ edges, s e ≠ t e) (b : Fin 3 → Bool) (a : ℂ) :
    (QubitGraph18.incidentPhase edges s t 0 b : ℂ) *
      (a * (QubitGraph18.phase edges s t (QubitGraph18.flip 0 b) : ℂ)) =
        a * (QubitGraph18.phase edges s t b : ℂ) :=
  QubitGraph18.stabilizer_fixes_amplitudes edges s t h 0 b a

example (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (maximallyEntangledProjector * (A ⊗ₖ Bᵀ)).trace = (3 : ℂ)⁻¹ * (A * B).trace := by
  simpa using ConstantSize23.born_trace A B
