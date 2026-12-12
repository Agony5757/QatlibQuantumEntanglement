module

public import QatlibQuantumEntanglement.Papers.PptMregs05.GhzWBalance
public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GHZ witness thresholds under dephasing

Weinstein, arXiv:0812.4612v1, §II, Eq. (3) and Fig. 1.
The input projector is normalized as used in the source's expectations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GhzDeath08

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open QatlibQuantumEntanglement.Papers.PptMregs05
open scoped ComplexOrder Topology

/-- Reverse both lower coordinates in the antidiagonal pairing. -/
def flipPair : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun p := (Fin.rev p.1, Fin.rev p.2)
  invFun p := (Fin.rev p.1, Fin.rev p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem flipPair_involutive : Function.Involutive flipPair := by
  intro p
  simp [flipPair]

/-- The common diagonal weight for an antidiagonal pair. -/
noncomputable def ghzDiagonal (q : ℝ) (p : Fin 2 × Fin 2) : ℝ :=
  (1 - q) / 8 + if p = (0, 0) then q / 2 else 0

/-- The damped coherence of the single GHZ pair. -/
noncomputable def ghzCoherence (q r : ℝ) (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 0) then ((q * r / 2 : ℝ) : ℂ) else 0

/-- The first-qubit blocks of the dephased GHZ mixture. The parameter
r is the coherence multiplier `exp (−3κt/2)` in the source. -/
noncomputable def dephasedGhz (q r : ℝ) : Matrix ThreeQubit ThreeQubit ℂ :=
  xState flipPair (ghzDiagonal q) (ghzDiagonal q) (ghzCoherence q r)

private theorem flipped_zero_label : flipPair (1, 1) = (0, 0) := by decide

private theorem ghzCoherence_at_flip (q r : ℝ) :
    ghzCoherence q r (flipPair (1, 1)) = ((q * r / 2 : ℝ) : ℂ) := by
  rw [flipped_zero_label]
  simp [ghzCoherence]

private theorem dephasedGhz_trace (q r : ℝ) : (dephasedGhz q r).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [dephasedGhz, xState, pairedLabel, flipPair, Fin.rev, Matrix.blockDiagonal,
    Matrix.submatrix_apply, ghzDiagonal, pairBlock]
  ring

set_option maxHeartbeats 2000000 in
private theorem dephasedGhz_overlap (q r : ℝ) :
    (ghzState * dephasedGhz q r).trace.re = (1 + 3 * q + 4 * q * r) / 8 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [ghzState, pureState, ghzAmplitude, vecMulVec_apply, dephasedGhz, xState, pairedLabel,
    flipPair, Fin.rev, Matrix.blockDiagonal, Matrix.submatrix_apply, ghzCoherence, ghzDiagonal,
    pairBlock, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_div]
  have h₂ : (starRingEnd ℂ) 2 = (2 : ℂ) := map_ofNat (starRingEnd ℂ) 2
  rw [h₂]
  norm_num [Complex.mul_re, Complex.ofReal_div]
  ring

/-- The GHZ projector as printed without the normalization in Eq. (3)
would make the displayed mixture have trace (1 + q). -/
theorem literalPrintedGhz_trace (q : ℝ) :
    ((((1 - q) / 8 : ℝ) : ℂ) • (1 : Matrix ThreeQubit ThreeQubit ℂ) +
      (q : ℂ) • pureState ghzAmplitude).trace = ((1 + q : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [Matrix.one_apply, pureState, ghzAmplitude, Matrix.vecMulVec_apply, Complex.ofReal_div]
  ring

/-- The W-class and GHZ-class detection operators are identity shifts of the normalized GHZ projector. -/
noncomputable def ghzWitness (c : ℝ) : Matrix ThreeQubit ThreeQubit ℂ :=
  (c : ℂ) • 1 - ghzState

/-- The exact dephased expectation of either identity-shifted witness. -/
theorem witness_trace (c q r : ℝ) :
    (ghzWitness c * dephasedGhz q r).trace.re = c - (1 + 3 * q + 4 * q * r) / 8 := by
  rw [ghzWitness, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    dephasedGhz_trace, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, dephasedGhz_overlap]

/-- The PPT threshold at the first-qubit cut is exactly the diagonal
budget of the pair that receives the partially transposed coherence. -/
theorem dephasedGhz_ppt_iff {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) :
    (partialTransposeRef (dephasedGhz q r)).PosSemidef ↔ q * (1 + 4 * r) ≤ 1 := by
  rw [dephasedGhz, partialTranspose_xState _ flipPair_involutive, xState_posSemidef_iff]
  have hb : 0 ≤ (1 - q) / 8 := by linarith
  have hc : 0 ≤ q * r / 2 := by positivity
  have hdiag (b : Fin 2 × Fin 2) : 0 ≤ ghzDiagonal q b := by
    unfold ghzDiagonal
    split_ifs
    · positivity
    · exact add_nonneg hb le_rfl
  have hsmall : ghzDiagonal q (1, 1) = (1 - q) / 8 := by simp [ghzDiagonal]
  constructor
  · intro h
    have hs := (h (1, 1)).2.2
    rw [ghzCoherence_at_flip,
      show star ((q * r / 2 : ℝ) : ℂ) = ((q * r / 2 : ℝ) : ℂ) from Complex.conj_ofReal _,
      hsmall, Complex.normSq_ofReal] at hs
    have hle : q * r / 2 ≤ (1 - q) / 8 := (sq_le_sq₀ hc hb).mp (by simpa only [pow_two] using hs)
    linarith
  · intro h b
    refine ⟨hdiag b, hdiag b, ?_⟩
    by_cases hf : flipPair b = (0, 0)
    · have hb' : b = (1, 1) := flipPair.injective (hf.trans flipped_zero_label.symm)
      subst b
      rw [ghzCoherence_at_flip,
      show star ((q * r / 2 : ℝ) : ℂ) = ((q * r / 2 : ℝ) : ℂ) from Complex.conj_ofReal _,
      hsmall, Complex.normSq_ofReal]
      have hle : q * r / 2 ≤ (1 - q) / 8 := by linarith
      simpa only [pow_two] using (sq_le_sq₀ hc hb).mpr hle
    · simp only [ghzCoherence, hf, ite_false, star_zero, Complex.normSq_zero]
      exact mul_nonneg (hdiag b) (hdiag b)

/-- With unit GHZ weight the W-class witness is negative at every finite time. -/
theorem wWitness_stays_negative (t : ℝ) :
    (ghzWitness (1 / 2) * dephasedGhz 1 (Real.exp (-3 * t / 2))).trace.re < 0 := by
  rw [witness_trace]
  linarith [Real.exp_pos (-3 * t / 2)]

/-- With unit GHZ weight the GHZ-class witness stops detecting at the
threshold (2log(2)/3). The expectation is zero at the threshold. -/
theorem ghzWitness_detected_iff (t : ℝ) :
    (ghzWitness (3 / 4) * dephasedGhz 1 (Real.exp (-3 * t / 2))).trace.re < 0 ↔
      t < (2 / 3) * Real.log 2 := by
  rw [witness_trace]
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have he : (1 / 2 : ℝ) < Real.exp (-3 * t / 2) ↔ t < (2 / 3) * Real.log 2 := by
    rw [← hhalf, Real.exp_lt_exp]
    constructor <;> intro h <;> linarith
  exact (show _ ↔ (1 / 2 : ℝ) < Real.exp (-3 * t / 2) by
    constructor <;> intro h <;> linarith).trans he

/-- The persistent negative W-class score at unit GHZ weight approaches
zero as dephasing time tends to infinity. -/
theorem wWitness_tendsto_zero :
    Filter.Tendsto (fun t : ℝ =>
      (ghzWitness (1 / 2) * dephasedGhz 1 (Real.exp (-3 * t / 2))).trace.re)
      Filter.atTop (𝓝 0) := by
  have hneg : Filter.Tendsto (fun t : ℝ => (-3 / 2 : ℝ) * t) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have h := (Real.tendsto_exp_atBot.comp hneg).const_mul (-1 / 2 : ℝ)
  have heq :
      (fun t : ℝ => (ghzWitness (1 / 2) * dephasedGhz 1 (Real.exp (-3 * t / 2))).trace.re) =
        fun t => (-1 / 2 : ℝ) * Real.exp ((-3 / 2 : ℝ) * t) := by
    funext t
    rw [witness_trace, show (-3 : ℝ) * t / 2 = (-3 / 2) * t by ring]
    ring
  rw [heq]
  simpa only [Function.comp_def, mul_zero] using h

end QatlibQuantumEntanglement.Papers.GhzDeath08
