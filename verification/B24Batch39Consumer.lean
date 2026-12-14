module

import QatlibQuantumEntanglement.Papers.AllPureBiloc17.BilocPureOptimum
import QatlibQuantumEntanglement.Papers.ColorMatch22.PerfectFractionalSet
import QatlibQuantumEntanglement.Papers.EnergyQrng19.EnergyBoundViolation
import QatlibQuantumEntanglement.Papers.ExpFullNet22.WaveplateObservables
import QatlibQuantumEntanglement.Papers.FullNetShare22.KgtMaximalViolation
import QatlibQuantumEntanglement.Papers.QecSelfHard24.TiltedCodewordAmplitudes
import QatlibQuantumEntanglement.Papers.QuantInflat19.InflationProjectionRules
import QatlibQuantumEntanglement.Papers.TimelikeNet22.UnsharpCriticalSteps

open Matrix QatlibQuantumEntanglement.Papers

example (θ : ℝ) (hc : Real.cos θ = 3 / Real.sqrt 13) (hs : Real.sin θ = 2 / Real.sqrt 13)
    (G : ℝ) :
    FullNetShare22.kgtCns (Real.pi / 2) 0 θ (-θ) = 3 * Real.cos θ + 2 * Real.sin θ ∧
      FullNetShare22.kgtNsC (Real.pi / 2) 0 θ (-θ) = 3 * Real.cos θ + 2 * Real.sin θ ∧
      3 * Real.cos θ + 2 * Real.sin θ ≤ Real.sqrt 13 ∧
      3 * Real.cos θ + 2 * Real.sin θ = Real.sqrt 13 ∧
      (3 ≤ Real.sqrt 13 * G ↔ 3 / Real.sqrt 13 ≤ G) :=
  ⟨(FullNetShare22.kgt_ideal_settings θ).1, (FullNetShare22.kgt_ideal_settings θ).2,
    FullNetShare22.three_cos_two_sin_le θ, FullNetShare22.ideal_value_eq θ hc hs,
    FullNetShare22.passive_threshold G⟩

example : 3 < Real.sqrt 13 ∧ 3 < 5 / Real.sqrt 2 :=
  ⟨FullNetShare22.sqrt13_gt_three, ExpFullNet22.five_div_sqrt_two_gt_three⟩

example (p : Fin 2 → Fin 2 → ℝ) (ω : Fin 2 → ℝ) (hnorm : ∀ x, p x 0 + p x 1 = 1)
    (hp : ∀ x, 0 ≤ p x 1) (hω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, p x 1 ≤ ω x) :
    EnergyQrng19.witnessExpr p ≤ 2 * (ω 0 + ω 1) :=
  EnergyQrng19.energy_bound p ω hnorm hp hω0 hω

example (η t r : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 10) (ht0 : 0 < t) (ht : t ≤ 1) (hr : 0 < r) :
    EnergyQrng19.witnessExpr
        (EnergyQrng19.quantumP η t r (η * t / 2) (1 / r)) =
      2 * |Real.exp (-η * (t * (η * t / 2) + r * (1 / r)) ^ 2) -
        Real.exp (-η * (r * (1 / r)) ^ 2)| ∧
      2 * (0 + (η * t / 2) ^ 2) <
        2 * |Real.exp (-η * (t * (η * t / 2) + r * (1 / r)) ^ 2) -
          Real.exp (-η * (r * (1 / r)) ^ 2)| :=
  ⟨EnergyQrng19.quantum_witness η t r (η * t / 2) (1 / r),
    EnergyQrng19.quantum_violation η t r hη0 hη ht0 ht hr⟩

example :
    TimelikeNet22.nextG (1 / 2) = 2 * (2 - Real.sqrt 3) ∧
      |2 * (2 - Real.sqrt 3) - 0.536| < 1 / 1000 ∧
      2 * (2 - Real.sqrt 3) < 4 / 5 ∧
      TimelikeNet22.nextG (1 / Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) ∧
      4 / 5 < 2 * (Real.sqrt 2 - 1) ∧
      1 < TimelikeNet22.nextG (TimelikeNet22.nextG (1 / Real.sqrt 2)) :=
  TimelikeNet22.unidirectional_and_bidirectional_critical_steps

example (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) :
    (1 < TimelikeNet22.nextG G ↔ 4 / 5 < G) :=
  TimelikeNet22.nextG_gt_one_iff G h0 h1

example (a b θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1) (h : a * Real.sin (2 * θ) = (1 + Real.cos (2 * θ)) * b) :
    a = Real.cos θ ∧ b = Real.sin θ :=
  QecSelfHard24.tilted_forces_codeword a b θ hθ0 hθ hb hn h

example (θ : ℝ) : QecSelfHard24.tiltedOp θ * QecSelfHard24.tiltedOp θ = 1 :=
  QecSelfHard24.tiltedOp_sq θ

example (k α γ c q : ℝ) (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ Real.pi / 2) (hc : 0 < c) (hq : 0 < q) :
    AllPureBiloc17.bilocPure k α γ ≤ 2 * Real.sqrt (1 + k) ∧
      2 < 2 * Real.sqrt (1 + c * q) :=
  ⟨AllPureBiloc17.bilocPure_le k α γ hk hα0 hα hγ0 hγ,
    AllPureBiloc17.entangled_pure_violate c q hc hq⟩

example (k α γ : ℝ) (hk0 : 0 < k) (hcosα : Real.cos α = 1 / Real.sqrt (1 + k))
    (hsinα : Real.sin α = Real.sqrt (k / (1 + k))) (hcosγ : Real.cos γ = 1 / Real.sqrt (1 + k))
    (hsinγ : Real.sin γ = Real.sqrt (k / (1 + k))) :
    AllPureBiloc17.bilocPure k α γ = 2 * Real.sqrt (1 + k) :=
  AllPureBiloc17.bilocPure_eq k α γ hk0 hcosα hsinα hcosγ hsinγ

example (adj : Fin 3 → Fin 4 → Bool) (hreg : ∀ i, ∑ j, (if adj i j then (1 : ℕ) else 0) = 3)
    (i : Fin 3) :
    (∀ j, 0 < ColorMatch22.oneTwoWeights j ∧ ColorMatch22.oneTwoWeights j < 1) ∧
      (∀ i, ∑ j, (if ColorMatch22.sourceParties i j then (1 : ℝ) else 0) *
          ColorMatch22.oneTwoWeights j = 1) ∧
      (∑ j, (if adj i j then (1 : ℝ) else 0) * ((1 : ℝ) / 3) = 1) ∧
      ColorMatch22.noMatchTriples.card = 6 ∧ (ColorMatch22.cyclicTriples 1).card = 3 ∧
      ColorMatch22.cyclicTriples 1 ∪ ColorMatch22.cyclicTriples 2 = ColorMatch22.noMatchTriples ∧
      (3 : ℝ) / 27 = 1 / 3 ^ 2 ∧ 3 * (1 / Real.sqrt 3) ^ 2 = 1 :=
  ⟨ColorMatch22.one_two_pfis.1, ColorMatch22.one_two_pfis.2,
    ColorMatch22.regular_pfis adj 3 (by decide) hreg i,
    ColorMatch22.noMatchTriples_card, ColorMatch22.cyclicTriples_one_card,
    ColorMatch22.cyclic_two_partition, ColorMatch22.cyclic_probability,
    ColorMatch22.three_color_state_norm⟩

example (O : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ i, (O i)ᴴ = O i)
    (hO : ∀ i j, O i * O j = if i = j then O i else 0) (i j : Fin 2) :
    O i * O i = O i ∧ O j * O i = if i = j then O i else 0 :=
  ⟨QuantInflat19.family_idem O hO i, QuantInflat19.family_left_ortho O hH hO i j⟩

example (i j : Fin 2) :
    (Matrix.diagonal (fun x : Fin 2 => if x = i then (1 : ℂ) else 0) *
        Matrix.diagonal (fun x : Fin 2 => if x = j then (1 : ℂ) else 0) =
      if i = j then Matrix.diagonal fun x => if x = i then (1 : ℂ) else 0 else 0) ∧
      (∑ i : Fin 2, Matrix.diagonal (fun x : Fin 2 => if x = i then (1 : ℂ) else 0)) = 1 :=
  ⟨QuantInflat19.diag_family_ortho i j, QuantInflat19.diag_family_sum_one⟩

example :
    ExpFullNet22.polObservable (Real.pi / 4) = ExpFullNet22.sigmaX ∧
      ExpFullNet22.polObservable 0 = ExpFullNet22.sigmaZ ∧
      ExpFullNet22.polObservable (Real.pi / 8) = (1 / Real.sqrt 2) • !![(1 : ℝ), 1; 1, -1] ∧
      ExpFullNet22.polObservable (-(Real.pi / 8)) = (1 / Real.sqrt 2) • !![(1 : ℝ), -1; -1, -1] :=
  ⟨ExpFullNet22.polObservable_pi_div_four, ExpFullNet22.polObservable_zero,
    ExpFullNet22.polObservable_pi_div_eight, ExpFullNet22.polObservable_neg_pi_div_eight⟩
