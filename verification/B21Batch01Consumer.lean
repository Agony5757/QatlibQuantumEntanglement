module

import QatlibQuantumEntanglement.Papers.BlochSep25.ProductMixture
import QatlibQuantumEntanglement.Papers.BoundWit24.KayWitness
import QatlibQuantumEntanglement.Papers.MdiNonlin21.IdealMeasurement
import QatlibQuantumEntanglement.Papers.MdiNonlin21.MeasurementIndependence
import QatlibQuantumEntanglement.Papers.MubWit15.Envelope
import QatlibQuantumEntanglement.Papers.RandWit24.WitnessError
import QatlibQuantumEntanglement.Papers.SymWit09.Covariance
import QatlibQuantumEntanglement.Papers.SymWit09.ObservableExpansion
import QatlibQuantumEntanglement.Papers.SymWit09.Realignment
import QatlibQuantumEntanglement.Papers.SymWit09.TransposedObservable
import QatlibQuantumEntanglement.Papers.TensorWit14.Detection
import QatlibQuantumEntanglement.Papers.TensorWit14.Indecomposability
import QatlibQuantumEntanglement.Papers.TensorWit14.SeparableInputs
import QatlibQuantumEntanglement.Papers.TensorWit14.Spanning
import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.BipartiteCriterion
import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.BlochProducts

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) :
    (PartialTranspose (outerProduct ψ)).det =
      -((BlochSep25.pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 4 :=
  BlochSep25.partialTranspose_det_eq_neg_concurrence_pow ψ hψ

example (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hρ : ∀ p q, ρ p.swap q = ρ p q) :
    SymWit09.flip * SymWit09.realign ρ = SymWit09.matrixUnitCorrelations ρ := by
  obtain ⟨hRealign, hCorrelations⟩ := SymWit09.realignment_of_symmetric ρ hρ
  exact hRealign.trans hCorrelations

example (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q)
    (h : ¬ (SymWit09.partialTransposeFirst ρ).PosSemidef) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      A.IsHermitian ∧ (A * A).trace = 1 ∧ (ρ * (A ⊗ₖ A)).trace.re < 0 :=
  SymWit09.exists_normalized_negative_correlation ρ hHerm hρ h

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) (ht : ρ.trace = 1)
    (M : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hspan : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian →
      ∃ x : Fin 4 → ℝ, A = ∑ i, (x i : ℂ) • M i) :
    (SymWit09.observableCovariance ρ M).PosSemidef ↔
      (SymWit09.partialTransposeFirst ρ).PosSemidef :=
  SymWit09.observableCovariance_posSemidef_iff_ppt ρ hHerm hρ ht M hM hspan

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hHerm : ρ.IsHermitian) (hρ : ∀ p q, ρ p.swap q = ρ p q) :
    let eigen := (SymWit09.partialTransposeFirst_hermitian ρ hHerm).eigenvalues
    ∃ i : Fin 2 × Fin 2, (∀ j, eigen i ≤ eigen j) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian ∧ (A * A).trace = 1 ∧
        (ρ * (A ⊗ₖ A)).trace.re = eigen i) := by
  obtain ⟨i, hmin, _, hopt⟩ := SymWit09.exists_least_eigenvalue_correlation ρ hHerm hρ
  exact ⟨i, hmin, hopt⟩

example :
    (SymWit09.partialTransposeFirst SymWit09.phaseProductState).PosSemidef ∧
      (SymWit09.phaseProductState * (SymWit09.imaginaryPauli.transpose ⊗ₖ
        SymWit09.imaginaryPauli)).trace.re = -1 :=
  ⟨SymWit09.phaseProductState_symmetric_ppt.2.2.2,
    SymWit09.phaseProductState_transposed_observable_counterexample.2⟩

example (c : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
    (ρ : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (p : Fin 2 → ℝ)
    (hc : ∀ k, 0 ≤ c k) (hM : ∀ k, (M k).IsHermitian)
    (hρ : ∀ j, (ρ j).IsHermitian) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    let avg := ∑ j, (p j : ℂ) • ρ j
    ∃ j, (SymWit09.sameObservableExpansion c M * (avg ⊗ₖ avg)).trace.re ≤
      (SymWit09.sameObservableExpansion c M * (ρ j ⊗ₖ ρ j)).trace.re :=
  SymWit09.exists_component_correlation_ge c M ρ p hc hM hρ hp hsum

example (W ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hW : (W * ρ).trace.re < 0) :
    let left : Matrix (Fin 1) (Fin 1) ℂ := 1
    let right : Matrix (Fin 1) (Fin 1) ℂ := 1
    (TensorWit14.extend left W right * TensorWit14.extend left ρ right).trace.re < 0 := by
  dsimp
  apply TensorWit14.extend_detects _ _ W ρ _ _ (a := 1) (b := 1) _ _ _ _ hW <;> simp

example (M : Matrix (Fin 2) (Fin 2) ℂ) : RandWit24.signTwirled M 0 1 = 0 := by
  rw [RandWit24.signTwirled_eq_diagonal]
  simp

example (L : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (R : Fin 2 → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (i : Fin 2 → Fin 2) (j : Fin 2 → Fin 3) (w : Fin 2 → ℝ)
    (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hmax : ε ≤ 1 / 3)
    (hL : ∀ μ t, (L μ t).PosSemidef) (hR : ∀ μ t, (R μ t).PosSemidef)
    (hcL : ∀ μ, ∑ t, L μ t = 1) (hcR : ∀ μ, ∑ t, R μ t = 1)
    (hiL : ∀ μ, RandWit24.measurementInfidelity (L μ) ≤ ε)
    (hiR : ∀ μ, RandWit24.measurementInfidelity (R μ) ≤ ε)
    (hW : 0 ≤ (ρ * (∑ μ, (w μ : ℂ) •
      (RandWit24.targetProjector (i μ) ⊗ₖ RandWit24.targetProjector (j μ)))).trace.re) :
    (5 * ε - 6 * ε ^ 2) * (∑ μ, if w μ < 0 then w μ else 0) ≤
      (ρ * (∑ μ, (w μ : ℂ) •
        (RandWit24.signTwirled (L μ (i μ)) ⊗ₖ RandWit24.signTwirled (R μ (j μ))))).trace.re := by
  have hl : (Fintype.card (Fin 2) : ℝ) * ε ≤ 1 := by
    norm_num
    linarith
  have hr : (Fintype.card (Fin 3) : ℝ) * ε ≤ 1 := by
    norm_num
    linarith
  have h := RandWit24.bipartite_signTwirled_witness_lower_bound L R i j w ρ hρ htrace
    ε hε hl hr hL hR hcL hcR hiL hiR hW
  dsimp only at h
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hcoeff : 2 * ε + 3 * ε - 2 * ε * (3 * ε) = 5 * ε - 6 * ε ^ 2 := by ring
  rwa [hcoeff] at h

example (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 4) (Fin 4) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hW : TensorWit14.IsWitness W) (hd : ¬ TensorWit14.IsDecomposable W) :
    TensorWit14.IsWitness (TensorWit14.extend P W Q) ∧
      ¬ TensorWit14.IsDecomposable (TensorWit14.extend P W Q) :=
  ⟨TensorWit14.extend_isWitness P W Q hP hQ hP0 hQ0 hW,
    TensorWit14.extend_indecomposable hP hQ hP0 hQ0 hd⟩

example (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix (Fin 4) (Fin 4) ℂ)
    (hW : TensorWit14.HasSpanningProperty (partialTransposeRef W)) :
    TensorWit14.HasSpanningProperty (partialTransposeRef (TensorWit14.extend P W Q)) :=
  TensorWit14.extend_partialTranspose_hasSpanningProperty P W Q hW

example (ψ : QState (Fin 2 × Fin 2)) :
    (PartialTranspose (BlochSep25.zeroKetMixture 1 ψ)).det = 0 := by
  rw [BlochSep25.partialTranspose_zeroKetMixture_det]
  simp

example (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) :
    (¬ IsSeparableState (BlochSep25.productKetMixture (1 / 2) (Ket 1) (Ket 1) ψ)) ↔
      (PartialTranspose (BlochSep25.productKetMixture (1 / 2) (Ket 1) (Ket 1) ψ)).det.re < 0 :=
  BlochSep25.productKetMixture_entangled_iff_negative_det (1 / 2) (Ket 1) (Ket 1)
    (normalized_ket 1) (normalized_ket 1) ψ hψ (by norm_num) (by norm_num)

example (w : (Bool × Bool) → Bool → ℝ) :
    BoundWit24.ghzMixture w (false, false, false) (true, false, true) = 0 :=
  BoundWit24.ghzMixture_apply_eq_zero w _ _ (by decide) (by decide)

example : BoundWit24.AllCutsPositive (BoundWit24.kayMatrix 2) ∧
    (BoundWit24.kayMatrix 2).PosSemidef ∧ (BoundWit24.kayMatrix 2).trace = 1 :=
  ⟨(BoundWit24.kayMatrix_allCutsPositive_iff 2 (by norm_num)).mpr (by norm_num),
    BoundWit24.kayMatrix_density 2 (by norm_num)⟩

example : ¬ BoundWit24.AllCutsPositive (BoundWit24.kayMatrix (3 / 2)) := by
  intro h
  have hmin := (BoundWit24.kayMatrix_allCutsPositive_iff (3 / 2) (by norm_num)).mp h
  norm_num at hmin

example :
    (BoundWit24.kayWitness (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) *
      BoundWit24.kayMatrix 2).trace.re < 0 := by
  apply BoundWit24.kayWitness_pi_div_four_negative 2 (by norm_num)
  have hs : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  linarith

example :
    (MubWit15.fourQubitPartialTranspose .AC (MubWit15.fourQubitMixture MubWit15.exampleWeights)).PosSemidef ∧
      MubWit15.envelopeAtOne MubWit15.exampleWeights 1 (-1) < 0 :=
  ⟨MubWit15.eq44_density_ppt.2.2 .AC, MubWit15.eq44_envelope_negative 1⟩

example (w : (Bool × Bool × Bool) → Bool → ℝ) :
    MubWit15.fourQubitMixture w (false, false, false, false) (true, false, true, true) = 0 :=
  MubWit15.fourQubitMixture_apply_eq_zero w _ _ (by decide) (by decide)

example (p : Fin 2 → ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (k : ℝ) (hk : 0 < k) (htrace : (MdiNonlin21.effective p A B).trace = ↑k) :
    IsSeparable ((k : ℂ)⁻¹ • MdiNonlin21.effective p A B) :=
  (MdiNonlin21.conditioned_separable p A B hp hA hB k hk htrace).1

example (p : Fin 2 → ℝ) (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (ω : Matrix (Fin 3) (Fin 3) ℂ) :
    MdiNonlin21.expectation (MdiNonlin21.effective p A B) (τ.transpose ⊗ₖ ω.transpose) =
      ∑ i, p i * ((A i * τ.transpose).trace * (B i * ω.transpose).trace).re :=
  MdiNonlin21.effective_product_expectation p A B τ ω

example (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (N : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (p : Fin 2 → ℝ) (σ : Fin 2 → Operator 2) (ω : Fin 2 → Operator 3)
    (τ : Operator 2) (ν : Operator 3) :
    MdiNonlin21.jointOutcomeProbability M N τ (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ν =
      MdiNonlin21.expectation
        (MdiNonlin21.effective p (fun i => MdiNonlin21.localOutcomeEffect M (σ i))
          (fun i => MdiNonlin21.localOutcomeEffect N (ω i))) (τ.transpose ⊗ₖ ν.transpose) :=
  MdiNonlin21.jointOutcomeProbability_eq_effective M N p σ ω τ ν

example (ρ H A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (φ ψ : QState (Fin 2 × Fin 3)) (s : ℝ) (hs : 0 < s) (hρ : IsSeparableState ρ)
    (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hX : MdiNonlin21.witnessSignal φ ψ = H + Complex.I • A)
    (hψ : ∀ (a : QState (Fin 2)) (b : QState (Fin 3)),
      Normalized a → Normalized b → Complex.normSq (star ψ ⬝ᵥ TensorState a b) ≤ s) :
    0 ≤ MdiNonlin21.functional s ρ (MdiNonlin21.parentWitness φ) H A :=
  MdiNonlin21.functional_nonneg_of_separable ρ H A φ ψ s hs hρ hH hA hX hψ

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : ρ.trace = 1)
    (τ : Fin 2 → Operator 2) (ν : Fin 2 → Operator 3)
    (α β γ : Fin 2 → ℝ) (s : ℝ) (hs : s ≠ 0) :
    let k := (2 : ℝ) * 3 * MdiNonlin21.jointOutcomeProbability
      (MdiNonlin21.bellOutcome 2) (MdiNonlin21.bellOutcome 3)
      ((2 : ℂ)⁻¹ • (1 : Operator 2)) ρ ((3 : ℂ)⁻¹ • (1 : Operator 3))
    let T j := (τ j).transpose ⊗ₖ (ν j).transpose
    MdiNonlin21.payoff s k (fun j => MdiNonlin21.jointOutcomeProbability
      (MdiNonlin21.bellOutcome 2) (MdiNonlin21.bellOutcome 3) (τ j) ρ (ν j)) α β γ < 0 ↔
      MdiNonlin21.functional s ρ (∑ j, (α j : ℂ) • T j) (∑ j, (β j : ℂ) • T j)
        (∑ j, (γ j : ℂ) • T j) < 0 := by
  simpa only [Nat.cast_ofNat] using
    MdiNonlin21.idealOutcome_payoff_negative_iff ρ hρ τ ν α β γ s hs

example (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.trace = 1) (hB : B.trace = 1)
    (O : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (P : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ)
    (u v α β : Fin 1 → ℂ) :
    (TwoQubitPpt09.extended u v α β
        (fun i => ((A ⊗ₖ B) * (O i ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ))).trace)
        (fun j => ((A ⊗ₖ B) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P j)).trace)
        (Matrix.of fun i j => ((A ⊗ₖ B) * (O i ⊗ₖ P j)).trace)).rank ≤ 1 := by
  have hf := TwoQubitPpt09.extended_product A B hA hB O P 1 1 u v α β
  simp only [one_mul] at hf
  rw [hf]
  exact Matrix.rank_vecMulVec_le _ _

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : IsSeparableMixed ρ)
    (G : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (H : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ)
    (hG : ∀ i, (G i).trace = 0) (hH : ∀ i, (H i).trace = 0)
    (hGorth : ∀ i j, ((G i).conjTranspose * G j).trace = if i = j then 2 else 0)
    (hHorth : ∀ i j, ((H i).conjTranspose * H j).trace = if i = j then 3 else 0)
    (u v α β : Fin 1 → ℂ) :
    (TwoQubitPpt09.extendedOf ρ G H 1 1 u v α β).traceNorm ≤
      Real.sqrt (Complex.normSq (u 0) + Complex.normSq (α 0)) *
      Real.sqrt (Complex.normSq (v 0) + 2 * Complex.normSq (β 0)) := by
  have h := TwoQubitPpt09.extendedOf_traceNorm_le_of_separable ρ hρ G H
    2 3 (by norm_num) (by norm_num) hG hH hGorth hHorth u v α β
  norm_num [Fintype.sum_unique, mul_div_assoc, mul_comm] at h
  have hnum (x : ℝ) : 6 * (x / 3) = 2 * x := by ring
  simpa only [hnum] using h
