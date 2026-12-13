module

import QatlibQuantumEntanglement.Papers.BrightChsh24.CoincidenceUncertainty
import QatlibQuantumEntanglement.Papers.DetectionLhv99.LossConditionedCorrelation
import QatlibQuantumEntanglement.Papers.GraphBell21.StarStabilizerBell
import QatlibQuantumEntanglement.Papers.IsotropBell05.IsotropicBellProbabilities
import QatlibQuantumEntanglement.Papers.PhotonChsh22.SequentialPhaseGame
import QatlibQuantumEntanglement.Papers.PhysTsirel11.FiniteTensorRealization
import QatlibQuantumEntanglement.Papers.RandomChsh15.AnticommutingChsh
import QatlibQuantumEntanglement.Papers.TwoQubitSos24.StateWeightedSquares

open Matrix Real
open QatlibQuantumEntanglement.Papers
open scoped Kronecker

example : PhotonChsh22.winProbability (π / 4) = cos (π / 8) ^ 2 :=
  PhotonChsh22.winProbability_optimum_cos_sq

example (E E' F F' : Matrix (Fin 3) (Fin 3) ℂ)
    (he : E.trace = 1) (he' : E'.trace = 1) (hf : F.trace = 1) (hf' : F'.trace = 1) :
    IsotropBell05.chValue 0 E E' F F' = -4 / 9 :=
  IsotropBell05.chValue_whiteNoise E E' F F' he he' hf hf'

example (X X' : Matrix (Fin 2) (Fin 2) ℂ) (Y Y' : Matrix (Fin 4) (Fin 4) ℂ)
    (hx : X * X = 1) (hx' : X' * X' = 1) (hy : Y * Y = 1) (hy' : Y' * Y' = 1)
    (hX : X' * X = -(X * X')) (hY : Y' * Y = -(Y * Y')) :
    let C := PptBell99.chsh X X' Y Y'
    (C * C) * (C * C) = (8 : ℂ) • (C * C) :=
  RandomChsh15.chsh_fourth_eq X X' Y Y' hx hx' hy hy' hX hY

example (u v : Fin 3 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, v x ≠ 0) :
    TwoQubitSos24.expectation u v ≤ ∑ x, ‖v x‖ :=
  TwoQubitSos24.expectation_le u v hu hv

example (α p m t : ℝ) (h : p + m ≠ 0) (ht : 0 < t) :
    BrightChsh24.propagatedVariance α (t * p) (t * m) = BrightChsh24.propagatedVariance α p m / t :=
  BrightChsh24.propagatedVariance_rescale α p m t h ht

example (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    PhysTsirel11.right (A := Fin 2) Q * PhysTsirel11.left (B := Fin 3) P = P ⊗ₖ Q :=
  (PhysTsirel11.tensor_effect_products P Q).2

example (s : Bool × (Fin 4 → Bool)) :
    GraphBell21.centerAction (GraphBell21.starKet 1) s = GraphBell21.starKet 1 s :=
  GraphBell21.center_fixes_starKet 1 s

example (α : ℝ) :
    -(∫ z : ℝ in -1..1, DetectionLhv99.angularAverage α z * DetectionLhv99.sign z) = -cos α :=
  DetectionLhv99.conditioned_correlation α
