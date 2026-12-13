module

import QatlibQuantumEntanglement.Papers.BilocChar22.FiniteEndpointMixture
import QatlibQuantumEntanglement.Papers.ContextSos20.SequentialAnticommutator
import QatlibQuantumEntanglement.Papers.DetectorSelf22.HonestDetectorProbe
import QatlibQuantumEntanglement.Papers.RobustMaxEnt25.WeylPairedReference
import QatlibQuantumEntanglement.Papers.SequentialRac19.SequentialPauliChannel
import QatlibQuantumEntanglement.Papers.SymmetricLhs19.SymmetricCoherenceBound
import QatlibQuantumEntanglement.Papers.TopoRobust24.TokenConservation
import QatlibQuantumEntanglement.Papers.WeakSwap18.BalancedWeakReversal

open Matrix QatlibQuantumEntanglement.Papers

example (t : Fin 3 → Bool) :
    (∀ i, TopoRobust24.triangleCount t i = 1) ↔ (∀ i, t i = t 0) :=
  TopoRobust24.triangle_all_one_iff t

example (c : ℝ) (X Z : Matrix (Fin 2) (Fin 2) ℂ) (hX : X*X = 1) (hZ : Z*Z = 1)
    (h : X*Z = -(Z*X)) :
    ((1/2 : ℝ) • (SequentialRac19.channel c X X + SequentialRac19.channel c Z X) =
      ((1+c)/2 : ℝ) • X) ∧
    ((1/2 : ℝ) • (SequentialRac19.channel c X Z + SequentialRac19.channel c Z Z) =
      ((1+c)/2 : ℝ) • Z) :=
  SequentialRac19.average_plane c X Z hX hZ h

example (p count : Fin 3 → ℝ) (hp : ∑ s, p s = 1) (η : ℝ) :
    (∑ s, ∑ b : Bool, p s * DetectorSelf22.flagWeight η b *
      (count s + if b then 1 else 0)) = (∑ s, p s * count s) + η :=
  DetectorSelf22.honest_probe_mean p hp count η

example :
    ‖(QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.maximallyEntangledProjector
        (I := Fin 2)) (0,0) (1,1)‖ = (1/2 : ℝ) :=
  SymmetricLhs19.even_bell_coherence

example (s t i j : ZMod 3) (c : ℂ) :
    RobustMaxEnt25.pairedWeyl s t 1 (RobustMaxEnt25.bellVector c) i j =
      RobustMaxEnt25.bellVector c i j :=
  RobustMaxEnt25.paired_weyl_fixes s t 1 c (by simp) i j

example (A B ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    (ρ * ContextSos20.ordered A B).trace + (ρ * ContextSos20.ordered B A).trace =
      (ρ * (A*B+B*A)).trace :=
  ContextSos20.sum_orders_trace A B ρ

example (p w : ℝ) (hp : p ≤ 1) (hw : w ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let K := WeakSwap18.reversal (1-(1-p)*(1-w)) * WeakSwap18.noJump p * WeakSwap18.noClick w
    K * ρ * Kᴴ = ((1-p)*(1-w) : ℝ) • ρ :=
  WeakSwap18.selected_state p w hp hw ρ

example (q r : Fin 2 → ℝ) (left right : Fin 2 → Bool → ℝ)
    (mid : Fin 2 → Fin 2 → Bool → ℝ) (h : ∀ s t, ∑ b, mid s t b = 1) (a c : Bool) :
    (∑ b, BilocChar22.planWeight q r left mid right a b c) =
      BilocChar22.endpointWeight q left a * BilocChar22.endpointWeight r right c :=
  BilocChar22.endpoint_weights_factor q r left mid right h a c
