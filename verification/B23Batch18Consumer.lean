module

import QatlibQuantumEntanglement.Papers.BellAssump24.FactorizedCorrelators
import QatlibQuantumEntanglement.Papers.ConeProj21.ProjectedFacetNormals
import QatlibQuantumEntanglement.Papers.EntropicBell14.FiniteConditionalEntropy
import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
import QatlibQuantumEntanglement.Papers.MultiBound09.DistillableSplitCount
import QatlibQuantumEntanglement.Papers.SpinChsh23.SpinPairScores
import QatlibQuantumEntanglement.Papers.StabBell20.PairedStabilizerBell
import QatlibQuantumEntanglement.Papers.TransBell13.CyclicTwoBodyCorrelations

open Matrix Real
open QatlibQuantumEntanglement.Papers

example (w : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    (w ᵥ* T) ⬝ᵥ z = w ⬝ᵥ (T *ᵥ z) :=
  ConeProj21.projected_ray_pairing w T z

example (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1) :
    |BellAssump24.value (fun x y => a x * b y)| ≤ 2 :=
  BellAssump24.factor_abs_le a b ha hb

example {G : Type*} [AddCommGroup G] [Fintype G] (a b : G → ℝ) (d : G) :
    TransBell13.correlationAt a b d = TransBell13.correlationAt b a (-d) :=
  TransBell13.reversed_correlation a b d

example (n : ℕ) :
    SpinChsh23.halfIntegerScore n (fun _ => SpinChsh23.pairScore (-(π / 4)) (π / 4) 0 (π / 2)) =
      -(2 * sqrt 2) :=
  SpinChsh23.halfIntegerScore_at_source n

example (p m M : ℝ) (w : Fin 7 → ℝ) (hm : 0 ≤ m) (hw : ∀ j, 0 ≤ w j)
    (ht : p + m + (∑ j, 2 * w j) = 1) (hΔ : 0 < p - m) (hM : 1 < M * (p - m)) :
    ((MultiBound09.nonDistillable (p - m) w).card : ℝ) + 1 < M :=
  MultiBound09.nonDistillable_count_lt p m M w hm hw ht hΔ hM

example (p : Fin 2 → Fin 3 → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    EntropicBell14.conditionalEntropy p =
      EntropicBell14.jointEntropy p - EntropicBell14.entropy (EntropicBell14.marginal p) :=
  EntropicBell14.conditionalEntropy_eq_joint_sub p hp

example (a b p q : Bool) : |StabBell20.localScore a b p q| = 2 :=
  StabBell20.localScore_abs a b p q

example :
    FullBloch25.score ![0,0,1] ![1,0,0] ![sqrt 2 / 2, 0, sqrt 2 / 2] ![-sqrt 2 / 2, 0, sqrt 2 / 2] =
      2 * sqrt 2 :=
  FullBloch25.score_great_circle
