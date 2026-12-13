module

import QatlibQuantumEntanglement.Papers.ConstrainedPM25.ParityObliviousAffine
import QatlibQuantumEntanglement.Papers.ExpNet20.ProductTargetFidelity
import QatlibQuantumEntanglement.Papers.GhzMeasure21.TiltedGhzBasisOverlap
import QatlibQuantumEntanglement.Papers.GraphSelf21.ProjectorGramWitness
import QatlibQuantumEntanglement.Papers.SteerFrame16.FiniteHiddenAssemblage
import QatlibQuantumEntanglement.Papers.TensorCert19.ConditionalScoreSaturation
import QatlibQuantumEntanglement.Papers.TiltedSos15.ChshSquareDecomposition
import QatlibQuantumEntanglement.Papers.UnreliableNet25.ProductSourcePostselection

open QatlibQuantumEntanglement.Papers
open Matrix

example (c : ℝ) (w : Fin 2 → ℝ) :
    (∑ x : Fin 2 → Bool,
      ConstrainedPM25.parity Finset.univ x * ConstrainedPM25.affine c w x) = 0 :=
  ConstrainedPM25.affine_parity_oblivious Finset.univ 0 1
    (Finset.mem_univ _) (Finset.mem_univ _) (by decide) c w

example (p : Bool → ℝ) (hp : ∑ o, p o = 1) (scale : ℝ) (hscale : scale ≠ 0) :
    scale * p true / (∑ t, scale * p t) = p true :=
  TensorCert19.independent_conditioning p hp scale hscale true

example (p accept : Fin 2 → Bool → ℝ) :
    (∑ hidden : Fin 2 → Bool, UnreliableNet25.accepted p accept hidden) =
      ∏ i, ∑ h, p i h * accept i h :=
  UnreliableNet25.acceptance_factorizes p accept

example (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b=1 ↔ a=1 ∧ b=1 :=
  ExpNet20.tensor_fidelity_one_iff a b ha ha' hb hb'

example (A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hA₀ : A₀*A₀=1) (hA₁ : A₁*A₁=1) (hB₀ : B₀*B₀=1) (hB₁ : B₁*B₁=1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    (2 * Real.sqrt 2 : ℝ) • 1 - TiltedSos15.bell A₀ A₁ B₀ B₁ =
      ((Real.sqrt 2)⁻¹ : ℝ) •
        (TiltedSos15.plusResidual A₀ B₀ B₁ * TiltedSos15.plusResidual A₀ B₀ B₁ +
          TiltedSos15.minusResidual A₁ B₀ B₁ * TiltedSos15.minusResidual A₁ B₀ B₁) :=
  TiltedSos15.chsh_sos A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ h₀₀ h₀₁ h₁₀ h₁₁

example (u : Fin 2 → ℝ) (P : Bool → Matrix (Fin 2) (Fin 2) ℝ) :
    (GraphSelf21.gram u P).PosSemidef :=
  GraphSelf21.gram_pos u P

example (D : Bool → Bool → Bool → ℝ) (H : Bool → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ x l, ∑ a, D x a l = 1) :
    (∑ a, SteerFrame16.assemblage D H true a) = ∑ l, H l :=
  SteerFrame16.common_marginal D H h true

example :
    let r : Fin 4 → Bool := fun _ => false
    let c := Real.cos (Real.pi / 4)
    let s := Real.sin (Real.pi / 4)
    (∑ u, GhzMeasure21.amplitude GhzMeasure21.printedPhase c s r u *
      GhzMeasure21.amplitude GhzMeasure21.printedPhase c s (GhzMeasure21.complement r) u) = 1 :=
  GhzMeasure21.printed_endpoint_overlap
