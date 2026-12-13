module

import QatlibQuantumEntanglement.Papers.BroadLift19.OutcomeLiftedBellScores
import QatlibQuantumEntanglement.Papers.CvNetwork25.QuasiprobabilitySpectrum
import QatlibQuantumEntanglement.Papers.GeneralChsh20.WeightedChshCorrelators
import QatlibQuantumEntanglement.Papers.GenuineSelf24.TripartiteHardyWitness
import QatlibQuantumEntanglement.Papers.JointBasis24.ElegantJointWeights
import QatlibQuantumEntanglement.Papers.LinearNetwork25.ConditionalStrategyMarginals
import QatlibQuantumEntanglement.Papers.NetworkBreak25.DepolarizingNetworkThreshold
import QatlibQuantumEntanglement.Papers.RobustSvet24.SvetlichnyThreeParty

open QatlibQuantumEntanglement.Papers

example : RobustSvet24.envelope 0 = 4 * Real.sqrt 2 :=
  (RobustSvet24.envelope_eq_iff 0 (by norm_num) (by norm_num)).mpr rfl

example (n : ℕ) : |CvNetwork25.eigenvalue (-2) n| ≤ 1 :=
  CvNetwork25.eigenvalue_abs_le (-2) (by norm_num) n

example (b : GenuineSelf24.PairBox) (hb : b.Valid) :
    GenuineSelf24.successWeight b 1 ≤
      GenuineSelf24.failureWeight b 0 + GenuineSelf24.forbiddenWeight b 1 0 :=
  GenuineSelf24.pair_witness_le b hb 1 0 (by norm_num) le_rfl le_rfl (by norm_num)

example (f : Fin 3 → Fin 2) (w : Fin 3 → ℝ) (a : Fin 2) :
    (∑ l ∈ Finset.univ.filter (fun j => f j ∈ (Finset.univ : Finset (Fin 2))),
      LinearNetwork25.conditioned f w Finset.univ Finset.univ a l) =
    LinearNetwork25.observed f w Finset.univ a /
      ∑ b, LinearNetwork25.observed f w Finset.univ b :=
  LinearNetwork25.outcome_marginal f w Finset.univ Finset.univ (Finset.mem_univ a)

example : GeneralChsh20.strategyScore 1 0 true true true true ≤
    2 * Real.sqrt 2 * max 1 0 :=
  GeneralChsh20.strategyScore_le 1 0 (by norm_num) le_rfl true true true true

example (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.trace = 0) :
    (NetworkBreak25.depolarize (1 / 2))^[2] A = (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) • A :=
  NetworkBreak25.repeated_traceless (1 / 2) 2 A h

example (c : BroadLift19.Table Bool Bool Bool Bool) (t : ℝ) :
    (∃ p : BroadLift19.Table Bool (Bool × Bool) Bool Bool,
      BroadLift19.IsNonsignaling p ∧ BroadLift19.score (BroadLift19.liftCoefficients (fun _ => Prod.fst) c) p = t) ↔
    (∃ p : BroadLift19.Table Bool Bool Bool Bool, BroadLift19.IsNonsignaling p ∧ BroadLift19.score c p = t) :=
  BroadLift19.attainable_score_iff (fun _ => Prod.fst) (fun _ b => (b, false)) (fun _ _ => rfl) c t

example : Complex.normSq (JointBasis24.amplitude Complex.I 1) = 1 / 2 :=
  JointBasis24.bell_endpoint.1
