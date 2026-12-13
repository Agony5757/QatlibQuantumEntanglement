module

import QatlibQuantumEntanglement.Papers.BellPoly25.DickePairOptimization
import QatlibQuantumEntanglement.Papers.DesignTsirel13.SingularSpaceAttainment
import QatlibQuantumEntanglement.Papers.FewSetting08.FewSettingSlices
import QatlibQuantumEntanglement.Papers.FiniteBellAct23.ConfidenceHyperoctahedron
import QatlibQuantumEntanglement.Papers.LandauerChsh18.ReversibleSequentialGame
import QatlibQuantumEntanglement.Papers.PentagonBell11.PentagonalProbabilities
import QatlibQuantumEntanglement.Papers.PhotonPair15.IdealPolarizationChsh
import QatlibQuantumEntanglement.Papers.PseudoPauli22.LogicalPauliPair

open Matrix Real
open QatlibQuantumEntanglement.Papers
open Qatlib.Concepts.ChannelTheory.Stinespring
open scoped Kronecker Matrix.Norms.L2Operator

example : |PhotonPair15.score 0 (π / 4) (π / 8) (3 * π / 8)| = 2 * sqrt 2 :=
  PhotonPair15.ideal_abs_score

example :
    PseudoPauli22.logicalX = (1 / 2 : ℂ) • (pauliZ ⊗ₖ pauliX - pauliX ⊗ₖ pauliZ) :=
  PseudoPauli22.logicalX_eq_pauli

example : PseudoPauli22.logicalX * PseudoPauli22.logicalX =
    PseudoPauli22.logicalZero + QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet.singletProjector :=
  PseudoPauli22.logicalX_square

example : LandauerChsh18.winCount
    (fun a b => decide (LandauerChsh18.tritShift b (LandauerChsh18.tritShift a 0) = 2)) = 4 :=
  LandauerChsh18.trit_wins

example (S : Set (Fin 3 → ℝ)) (hS : Convex ℝ S) (hv : ∀ s i, FiniteBellAct23.signedAxis s i ∈ S)
    (x : Fin 3 → ℝ) (hx : ∑ i, |x i| ≤ 1) : x ∈ S :=
  FiniteBellAct23.oneBall_certified_by_vertices S hS hv x hx

example (a b c : ℝ) : FewSetting08.threeValue 1 (-1) (-1) a b c = -a + b + c :=
  FewSetting08.remaining_slice a b c

example (g : Matrix (Fin 2) (Fin 3) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
    (W : Matrix (Fin 3) (Fin 2) ℝ) (α : Matrix (Fin 2) (Fin 4) ℝ)
    (hG : g * W = ‖g‖ • V) (hu : ∀ i, ∑ k, DesignTsirel13.alice V α i k ^ 2 = 1) :
    InvTsirel14.value g (DesignTsirel13.alice V α) (DesignTsirel13.bob (I := Fin 2) W α) =
      ‖g‖ * sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 3)) :=
  DesignTsirel13.value_attains g V W α hG hu

example (A : Fin 4 → ℝ) (i : Fin 4) :
    BellPoly25.pairedScore A (BellPoly25.equalPair i) (BellPoly25.equalPair i) = A i / 2 :=
  (BellPoly25.equalPair_attains A i).2

example (A B : Bool → ℝ) (E : Bool → Bool → ℝ) :
    PentagonBell11.secondValue A B E =
      3 / 2 + (E false false + E false true + E true false - E true true) / 4 :=
  PentagonBell11.secondValue_eq_chsh A B E
