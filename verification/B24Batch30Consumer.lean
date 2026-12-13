module

import QatlibQuantumEntanglement.Papers.ChainSelf15.ChainedBellAngles
import QatlibQuantumEntanglement.Papers.CompiledTilt24.CompiledTiltExtractors
import QatlibQuantumEntanglement.Papers.CtxSelfRand24.DecoupledOutcomeState
import QatlibQuantumEntanglement.Papers.FiniteSelf18.AverageFidelityCertificate
import QatlibQuantumEntanglement.Papers.GateSelf99.GateReturnProbabilities
import QatlibQuantumEntanglement.Papers.StabSubspace20.CommonFixedProjector
import QatlibQuantumEntanglement.Papers.TheorySelf20.AdaptiveChshPayoff
import QatlibQuantumEntanglement.Papers.TrustedInput19.TrustedQubitTomography

open QatlibQuantumEntanglement.Papers
open Matrix

example (p : Bool → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hp : ∑ a, p a = 1) :
    (CtxSelfRand24.cqState p ρ).trace = ρ.trace :=
  CtxSelfRand24.cqState_trace p ρ hp

example (F G : Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i, TrustedInput19.probe F i = TrustedInput19.probe G i) :
    F = G :=
  TrustedInput19.probe_injective (funext h)

example (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G * G = 1) :
    StabSubspace20.positivePart G * StabSubspace20.positivePart G = StabSubspace20.positivePart G :=
  StabSubspace20.positivePart_idempotent G hG

example (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (((1 + Real.cos 0) / 2 : ℝ) +
      (((1 - Real.cos 0) / 2 : ℝ) : ℂ) * z) =
    (1 + Real.cos 0 ^ 2 + Real.sin 0 ^ 2 * z.re) / 2 :=
  GateSelf99.weighted_phase_probability 0 z hz

example (w S : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    FiniteSelf18.fidelityBound (∑ i, w i * S i) ≤ ∑ i, w i * FiniteSelf18.fidelityBound (S i) :=
  FiniteSelf18.fidelityBound_average w S hw hn

example (A C : Bool → Bool) : TheorySelf20.wins 0 A C ≤ 3 :=
  TheorySelf20.wins_le 0 A C

example (B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ) (h₀ : B₀ * B₀ = 1) (h₁ : B₁ * B₁ = 1) :
    CompiledTilt24.zExtractor 1 B₀ B₁ * CompiledTilt24.xExtractor 1 B₀ B₁ +
      CompiledTilt24.xExtractor 1 B₀ B₁ * CompiledTilt24.zExtractor 1 B₀ B₁ = 0 :=
  CompiledTilt24.extractor_anticommutator 1 1 B₀ B₁ h₀ h₁

example (d : ℝ) : ChainSelf15.planeScore 3 d = 2 * 3 * Real.cos d :=
  ChainSelf15.planeScore_eq 3 d
