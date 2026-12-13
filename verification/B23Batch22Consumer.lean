module

import QatlibQuantumEntanglement.Papers.SpinOneChsh25.SpinOneObservables
import QatlibQuantumEntanglement.Papers.PositionBell09.ProjectionCommutator
import QatlibQuantumEntanglement.Papers.GhzTailor19.GhzModularCorrelators
import QatlibQuantumEntanglement.Papers.Bilateral22.BilateralPauliNoise
import QatlibQuantumEntanglement.Papers.TropicalBell24.ClosedWalkPotential
import QatlibQuantumEntanglement.Papers.HomogBell11.AffineHomogenization
import QatlibQuantumEntanglement.Papers.LocalCtx24.ContextualTradeoff
import QatlibQuantumEntanglement.Papers.VerticalBell07.VerticalSchmidtScore

open QatlibQuantumEntanglement.Papers
open Qatlib.Concepts.ChannelTheory.Stinespring
open scoped Kronecker ComplexOrder

example (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hp : ρ.PosSemidef) (hn : ρ.trace = 1)
    (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    |(ρ * SpinOneChsh25.observable x y z).trace.re| ≤ 1 :=
  SpinOneChsh25.expectation_abs_le ρ hp hn x y z h

example {R : Type*} [Ring R] (P Q : R) (hp : P * P = P) (hq : Q * Q = Q) :
    -(PositionBell09.commutator P Q * PositionBell09.commutator P Q) =
      PositionBell09.central P Q * (1 - PositionBell09.central P Q) :=
  PositionBell09.commutator_square P Q hp hq

example {d : ℕ} {w : ℂ} (hd : 0 < d) (h : IsPrimitiveRoot w d) (k : ℕ) :
    (∑ j ∈ Finset.range d, (w ^ k) ^ j) / (d : ℂ) = if d ∣ k then 1 else 0 :=
  GhzTailor19.modular_indicator hd h k

example (θ : ℝ) (s : ℂ) (ρ : Bilateral22.PairMatrix) :
    (Bilateral22.aliceChannel θ (Bilateral22.bobChannel s ρ) * (pauliZ ⊗ₖ pauliZ)).trace =
      (1/2 : ℂ) * (Real.sin θ ^ 2 : ℝ) * (ρ * (pauliZ ⊗ₖ pauliZ)).trace :=
  Bilateral22.bilateral_zz θ s ρ

example {I V : Type*} [Fintype I] [Nonempty I] (w : V → V → ℝ) (x : I → V) (n : I ≃ I)
    (p : V → ℝ) (r : ℝ) (h : ∀ a b, 0 ≤ w a b + p a - p b - r) :
    r ≤ TropicalBell24.cost w x n / (Fintype.card I : ℝ) :=
  TropicalBell24.mean_le_of_potential w x n p r h

example {I J : Type*} [Fintype I] [Fintype J] (c M : ℝ) (α : I → ℝ) (β : J → ℝ)
    (γ : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) (h : HomogBell11.affine c α β γ a b = M) :
    HomogBell11.homogeneous c M α β γ 1 1 a b = M/2 :=
  HomogBell11.homogeneous_attained c M α β γ a b h

example {V : Type*} [Fintype V] (w bell ctx : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hn : ∑ v, w v = 1) (hb : ∀ v, bell v ≤ 1) (hc : ∀ v, ctx v ≤ 1)
    (h : ∀ v, bell v ≤ 0 ∨ ctx v ≤ 0) :
    LocalCtx24.average w bell + LocalCtx24.average w ctx ≤ 1 :=
  LocalCtx24.tradeoff_of_vertex_cases w bell ctx hw hn hb hc h

example (θ : ℝ) : 2 < VerticalBell07.score θ ↔ Real.sqrt 2 - 1 < Real.sin θ :=
  VerticalBell07.score_violation_iff θ
