module

import QatlibQuantumEntanglement.Papers.CarrierPurif25.CarrierBellUpdate
import QatlibQuantumEntanglement.Papers.ExpActBound11.SmolinActivationTable
import QatlibQuantumEntanglement.Papers.ExpDistill26.HoeffdingDivergenceGap
import QatlibQuantumEntanglement.Papers.NonDegDist26.AmplitudeDampingChoi
import QatlibQuantumEntanglement.Papers.OneShotDist19.PureSchmidtOverlap
import QatlibQuantumEntanglement.Papers.SdpDistill16.PptSdpWeakDuality
import QatlibQuantumEntanglement.Papers.SymBound25.SymmetricBipartitionReduction
import QatlibQuantumEntanglement.Papers.VqcPurif22.MultiDofPurification

open Matrix QatlibQuantumEntanglement.Papers
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

example {fp fs : ℝ} (hfp0 : 0 < fp) (hfp1 : fp < 1) (hfs0 : 0 < fs) (hfs1 : fs < 1) :
    (fp < VqcPurif22.purifFidelity fp fs ↔ 1 / 2 < fs) ∧
      (fp < fp ^ 2 / (fp ^ 2 + (1 - fp) ^ 2) ↔ 1 / 2 < fp) :=
  ⟨VqcPurif22.purifFidelity_gt_iff hfp0 hfp1 hfs0 hfs1,
    VqcPurif22.psbz_gain_iff hfp0 hfp1⟩

example (ρ R U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hR1 : (1 - R).PosSemidef) (hR2 : (1 + R).PosSemidef)
    (hR_ppt : (partialTransposeRef R).PosSemidef)
    (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hdual : (partialTransposeRef (U - V) - ρ).PosSemidef) :
    (partialTransposeRef ρ * R).trace ≤ (U + V).trace ∧
      partialTransposeRef ((3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - 1) =
        (2 : ℂ) • 1 ∧
      (3 / 2 : ℝ) < 5 / 3 :=
  ⟨SdpDistill16.sdp_weak_duality ρ R U V hR1 hR2 hR_ppt hU hV hdual,
    SdpDistill16.slater_dual_difference,
    SdpDistill16.prop5_strict_separation.2⟩

example {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (M : ℝ) :
    (1 : ℝ) < (3 / 4 : ℝ) * Real.logb 2 3 ∧
      ExpDistill26.secondVariant α < 1 - (1 / 2 : ℝ) * Real.logb 2 3 ∧
      0 ≤ ExpDistill26.secondVariant α ∧
      ∃ β : ℝ, 0 < β ∧ β < 1 ∧ M < ExpDistill26.firstVariant n β :=
  ⟨ExpDistill26.rate_one_lt_umegaki,
    ExpDistill26.secondVariant_lt_limit hα0 hα1,
    ExpDistill26.secondVariant_nonneg hα0 hα1,
    ExpDistill26.firstVariant_unbounded n M⟩

example (x w : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (hx : ∑ i, x i ^ 2 = 1) (hinf : ∀ i, |w i| ≤ 1) (hl2 : ∑ i, w i ^ 2 ≤ m) :
    (∑ i, x i * w i) ^ 2 / m ≤ 1 :=
  OneShotDist19.pure_fidelity_le_one x w m hm hx hinf hl2

example {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v : Fin 4 → ℝ) (p γ₁ : ℝ) :
    (NonDegDist26.adKraus0 γ)ᵀ * NonDegDist26.adKraus0 γ +
        (NonDegDist26.adKraus1 γ)ᵀ * NonDegDist26.adKraus1 γ = 1 ∧
      (NonDegDist26.adChoi γ).trace = 1 ∧
      0 ≤ ∑ i, ∑ j, v i * NonDegDist26.adChoi γ i j * v j ∧
      p * (NonDegDist26.adChoi γ).trace + (1 - p) * (NonDegDist26.adChoi γ₁).trace = 1 :=
  ⟨NonDegDist26.adKraus_complete h0 h1,
    NonDegDist26.adChoi_trace γ,
    NonDegDist26.adChoi_quadForm_nonneg h0 h1 v,
    NonDegDist26.flagged_mixture_trace p γ γ₁⟩

example (N k : ℕ) (hN : N ≤ 3) (hk0 : 0 < k) (hkN : k < N) :
    SymBound25.symDim k * SymBound25.symDim (N - k) ≤ 6 ∧
      6 < SymBound25.symDim 2 * SymBound25.symDim (4 - 2) :=
  ⟨SymBound25.n_le_three_ppt_complete N k hN hk0 hkN,
    SymBound25.n4_first_beyond_six.2.2⟩

example (a b i : ExpActBound11.BellIdx) :
    (ExpActBound11.bsmAmplitude a b i) ^ 2 =
        (if i = ExpActBound11.tableI b a then (1 / 4 : ℝ) else 0) ∧
      (∑ _j : ExpActBound11.BellIdx, (1 : ℝ)) = 4 ∧
      (∑ _j : ExpActBound11.BellIdx, (1 : ℝ)) ≠ 1 :=
  ⟨ExpActBound11.tableI_exact a b i,
    ExpActBound11.printed_eq1_eq3_missing_quarter.2.2.1,
    ExpActBound11.printed_eq1_eq3_missing_quarter.2.2.2.1⟩

example (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ)
    (hP : 0 < CarrierPurif25.succProb p00 p01 p10 p11 q00 q01 q10 q11)
    (hq00 : 0 < q00) (hq01 : 0 ≤ q01) :
    (∑ i : Fin 4, CarrierPurif25.updatedBell p00 p01 p10 p11 q00 q01 q10 q11 i = 1) ∧
      (q00 < CarrierPurif25.updatedBell p00 p01 p10 p11 q00 q01 q10 q11 0 ↔
        q00 * CarrierPurif25.succProb p00 p01 p10 p11 q00 q01 q10 q11 < q00 * p00 + q11 * p01) ∧
      CarrierPurif25.updatedBell 1 0 0 0
          (CarrierPurif25.updatedBell 1 0 0 0 q00 0 0 q01 0)
          (CarrierPurif25.updatedBell 1 0 0 0 q00 0 0 q01 1) 0 0 0 = 1 :=
  ⟨CarrierPurif25.updatedBell_sum_one p00 p01 p10 p11 q00 q01 q10 q11 (ne_of_gt hP),
    CarrierPurif25.fidelity_gain_iff p00 p01 p10 p11 q00 q01 q10 q11 hP,
    (CarrierPurif25.noiseless_two_round_purification q00 q01 hq00 hq01).2.2.2.2⟩
