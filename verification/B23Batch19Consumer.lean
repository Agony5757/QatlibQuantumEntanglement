module

import QatlibQuantumEntanglement.Papers.RelaxedBell18.MeasurementDependence
import QatlibQuantumEntanglement.Papers.AlmostFacet20.CliqueProbabilities
import QatlibQuantumEntanglement.Papers.WernerBell08.WernerChsh
import QatlibQuantumEntanglement.Papers.MacroBell19.FiniteCovariances
import QatlibQuantumEntanglement.Papers.PseudoGame25.MagicSquareParity
import QatlibQuantumEntanglement.Papers.OpticDisord25.CoincidenceCorrelations
import QatlibQuantumEntanglement.Papers.HardyBell10.HardyChsh
import QatlibQuantumEntanglement.Papers.QftChsh24.GaussianWeylCorrelations

open QatlibQuantumEntanglement.Papers

example {H : Type*} [Fintype H] (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x y h, 0 ≤ p x y h) (hn : ∀ x y, ∑ h, p x y h = 1) :
    |RelaxedBell18.score p a b| ≤ 2 + min (RelaxedBell18.aliceDependence p +
      RelaxedBell18.bobDependence p +
      min (RelaxedBell18.aliceDependence p) (RelaxedBell18.bobDependence p)) 2 :=
  RelaxedBell18.score_abs_le_relaxed p a b hp hn

example {V E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (adjacent : V → V → Prop) (C : Finset V) (hC : (C : Set V).Pairwise adjacent)
    (v : V → E) (hu : ∀ i, ‖v i‖ = 1)
    (ho : ∀ i j, adjacent i j → inner ℝ (v i) (v j) = 0) (ψ : E) (hψ : ‖ψ‖ = 1) :
    ∑ i ∈ C, AlmostFacet20.eventWeight ψ (v i) ≤ 1 :=
  AlmostFacet20.clique_sum_le_one adjacent C hC v hu ho ψ hψ

example (p : ℝ) (hp : 0 ≤ p) :
    2 < |WernerBell08.score p 0 (Real.pi / 4) (Real.pi / 8) (3 * Real.pi / 8)| ↔
      1 / Real.sqrt 2 < p :=
  WernerBell08.score_violation_iff p hp

example {Ω I : Type*} [Fintype Ω] [Fintype I] (w : Ω → ℝ) (X Y : I → Ω → ℝ)
    (h : ∀ i j, i ≠ j → MacroBell19.mean w (fun ω => X i ω * Y j ω) =
      MacroBell19.mean w (X i) * MacroBell19.mean w (Y j)) :
    MacroBell19.covariance w (fun ω => ∑ i, X i ω) (fun ω => ∑ i, Y i ω) =
      ∑ i, MacroBell19.covariance w (X i) (Y i) :=
  MacroBell19.covariance_independent_pairs w X Y h

example : ∃ a b : PseudoGame25.Answers, PseudoGame25.AliceParity a ∧ PseudoGame25.BobParity b ∧
    PseudoGame25.agreement a b = 8 / 9 :=
  PseudoGame25.agreement_attained

example (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 < a + b + c + d) : |OpticDisord25.correlation a b c d| ≤ 1 :=
  OpticDisord25.correlation_abs_le_one a b c d ha hb hc hd ht

example (p : HardyBell10.Table) (hp : HardyBell10.NoSignaling p)
    (h10 : p true false true true = 0) (h01 : p false true true true = 0)
    (hgap : p false false false false < p true true true true) : 2 < HardyBell10.bell p :=
  HardyBell10.bell_violation_of_gap p hp h10 h01 hgap

example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E) (h : inner ℝ f g = 0) :
    QftChsh24.gaussian (f + g) = QftChsh24.gaussian f * QftChsh24.gaussian g ∧
      QftChsh24.gaussian (f - g) = QftChsh24.gaussian f * QftChsh24.gaussian g :=
  QftChsh24.gaussian_factor_of_orthogonal f g h
