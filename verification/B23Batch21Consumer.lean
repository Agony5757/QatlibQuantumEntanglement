module

import QatlibQuantumEntanglement.Papers.GhzLocal21.GhzPostselection
import QatlibQuantumEntanglement.Papers.MultiUpper16.SignedBellAverages
import QatlibQuantumEntanglement.Papers.NessBell20.XStateChshParameters
import QatlibQuantumEntanglement.Papers.LiangBell08.BinaryMomentCoordinates
import QatlibQuantumEntanglement.Papers.FreqBinBell16.FrequencyBinVisibility
import QatlibQuantumEntanglement.Papers.CustomSos23.FiniteSosCertificates
import QatlibQuantumEntanglement.Papers.ElegantBound24.ElegantDirectionBound
import QatlibQuantumEntanglement.Papers.QuantumBell19.AngularFourCycles

open QatlibQuantumEntanglement.Papers
open Matrix InnerProductGeometry
open scoped ComplexOrder

example (a b c : Bool → Bool) : |GhzLocal21.score a b c| = 2 :=
  GhzLocal21.score_abs_eq_two a b c

example {H S : Type*} [Fintype H] [Fintype S] (w : H → ℝ) (payoff : H → S → ℝ) (B : ℝ)
    (h : ∀ k, |MultiUpper16.localValue payoff k| ≤ B) :
    |MultiUpper16.value w payoff| ≤ MultiUpper16.totalVariation w * B :=
  MultiUpper16.signed_value_abs_le w payoff B h

example (a b c d u v : ℝ) (x y : Fin 3 → ℝ) :
    NessBell20.correlation a b c d u v x y =
      2 * (u + v) * x 0 * y 0 + 2 * (v - u) * x 1 * y 1 + (a + d - b - c) * x 2 * y 2 :=
  NessBell20.correlation_eq a b c d u v x y

example (p : Bool → Bool → ℝ)
    (h : p false false + p false true + p true false + p true true = 1) (a b : Bool) :
    LiangBell08.fromMoments (LiangBell08.alice p) (LiangBell08.bob p) (LiangBell08.corr p) a b =
      p a b :=
  LiangBell08.fromMoments_roundtrip p h a b

example (G N k phase : ℝ) (hk : k ≠ 0) (hGN : G + N ≠ 0) :
    (FreqBinBell16.counts G N k phase 1 -
      FreqBinBell16.counts G N k (phase + Real.pi) 1) /
      (FreqBinBell16.counts G N k phase 1 +
        FreqBinBell16.counts G N k (phase + Real.pi) 1) =
      FreqBinBell16.visibility G N * Real.cos phase :=
  FreqBinBell16.twoDetector_eq G N k phase hk hGN

example {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] (ρ S : Matrix I I ℂ)
    (M : ℝ) (Q : K → Matrix I I ℂ) (hρ : ρ.PosSemidef) (hn : ρ.trace = 1)
    (hQ : (M : ℂ) • 1 - S = CustomSos23.squares Q) : (ρ * S).trace.re ≤ M :=
  CustomSos23.bound_of_certificate ρ S M Q hρ hn hQ

example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (b₁ b₂ b₃ b₄ : E)
    (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1) (h₄ : ‖b₄‖ = 1) :
    (∑ i, ‖ElegantBound24.groups b₁ b₂ b₃ b₄ i‖ ^ 2) ≤ 16 :=
  ElegantBound24.group_energy_le b₁ b₂ b₃ b₄ h₁ h₂ h₃ h₄

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v x y : E) :
    angle u y + angle v x + angle v y - angle u x ≤ 2 * Real.pi :=
  QuantumBell19.angle_cycle_upper u v x y
