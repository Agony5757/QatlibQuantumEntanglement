module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent-state encoding and GHZ/W witness bounds

ArXiv:1401.7919v2, Eqs. (8)–(14). The nonorthogonal coherent states are encoded in a qubit by
`|−αv⟩ = p|0⟩+√(1−p²)|1⟩`, with `p = exp(−2|α|²|v|²)`. The normalization and positivity of this
encoding are proved. On every `1|23` product cut, Cauchy–Schwarz gives the GHZ and W squared
overlap bounds `1/2` and `2/3`; both are attained. The cavity dynamics, photon-loss simulations
and mixed-state witness optimization remain outside this module.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.CqedEcsGhzW14

/-- Coherent-state overlap used by the encoding (9), for real amplitude parameters. -/
noncomputable def coherentOverlap (a v : ℝ) : ℝ := Real.exp (-2 * a ^ 2 * v ^ 2)

theorem coherentOverlap_pos (a v : ℝ) : 0 < coherentOverlap a v := Real.exp_pos _

theorem coherentOverlap_le_one (a v : ℝ) : coherentOverlap a v ≤ 1 := by
  unfold coherentOverlap
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ a ^ 2 * v ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg v)
  nlinarith

/-- Normalization of the two-dimensional coherent-state encoding. -/
theorem coherentEncoding_norm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 + (Real.sqrt (1 - p ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt]
  · ring
  · nlinarith [sq_nonneg p]

theorem coherentEncoding_orthogonalCoefficient_nonneg (p : ℝ) :
    0 ≤ Real.sqrt (1 - p ^ 2) := Real.sqrt_nonneg _

/-- The specific coherent overlap gives a normalized qubit encoding. -/
theorem coherentEncoding_coherentOverlap_norm (a v : ℝ) :
    coherentOverlap a v ^ 2 + (Real.sqrt (1 - coherentOverlap a v ^ 2)) ^ 2 = 1 :=
  coherentEncoding_norm _ (coherentOverlap_pos a v).le (coherentOverlap_le_one a v)

/-- Squared overlap of GHZ with a product vector on a `1|23` cut. -/
noncomputable def ghzOverlapSq (a b c d : ℝ) : ℝ := (a * c + b * d) ^ 2 / 2

theorem ghzOverlapSq_le_half (a b c d : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) : ghzOverlapSq a b c d ≤ 1 / 2 := by
  unfold ghzOverlapSq
  have h : (a * c + b * d) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- The GHZ bound is attained by `|+⟩⊗|Φ⁺⟩`. -/
theorem ghzOverlapSq_attained :
    ghzOverlapSq (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ghzOverlapSq
  field_simp
  nlinarith

/-- Squared W overlap with a product vector on a `1|23` cut; `f` is the unused `|11⟩` coefficient. -/
noncomputable def wOverlapSq (a b c d e _f : ℝ) : ℝ := (a * d + a * e + b * c) ^ 2 / 3

theorem wOverlapSq_le_two_thirds (a b c d e f : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 1) :
    wOverlapSq a b c d e f ≤ 2 / 3 := by
  unfold wOverlapSq
  have hcs : (a * d + a * e + b * c) ^ 2 ≤
      (a ^ 2 + a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a * e - a * d), sq_nonneg (a * c - b * d),
      sq_nonneg (a * c - b * e)]
  have hx : a ^ 2 + a ^ 2 + b ^ 2 ≤ 2 := by nlinarith
  have hy : d ^ 2 + e ^ 2 + c ^ 2 ≤ 1 := by nlinarith [sq_nonneg f]
  have hy0 : 0 ≤ d ^ 2 + e ^ 2 + c ^ 2 := by positivity
  have hmul := mul_le_mul hx hy hy0 (by norm_num : (0 : ℝ) ≤ 2)
  have h : (a * d + a * e + b * c) ^ 2 ≤ 2 := by
    apply le_trans hcs
    norm_num at hmul ⊢
    exact hmul
  linarith

/-- The W bound is attained by `|0⟩⊗(|01⟩+|10⟩)/√2`. -/
theorem wOverlapSq_attained :
    wOverlapSq 1 0 0 (1 / Real.sqrt 2) (1 / Real.sqrt 2) 0 = 2 / 3 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold wOverlapSq
  field_simp
  nlinarith

/-- Expectation of the GHZ witness (10) in terms of squared fidelity. -/
noncomputable def ghzWitnessExpectation (fidelity : ℝ) : ℝ := 1 / 2 - fidelity

/-- Expectation of the W witness (13) in terms of squared fidelity. -/
noncomputable def wWitnessExpectation (fidelity : ℝ) : ℝ := 2 / 3 - fidelity

theorem ghzWitness_nonnegative_of_overlap_le {f : ℝ} (hf : f ≤ 1 / 2) : 0 ≤ ghzWitnessExpectation f := by
  unfold ghzWitnessExpectation
  linarith

theorem wWitness_nonnegative_of_overlap_le {f : ℝ} (hf : f ≤ 2 / 3) : 0 ≤ wWitnessExpectation f := by
  unfold wWitnessExpectation
  linarith

theorem ghzWitness_detects {f : ℝ} (hf : 1 / 2 < f) : ghzWitnessExpectation f < 0 := by
  unfold ghzWitnessExpectation
  linarith

theorem wWitness_detects {f : ℝ} (hf : 2 / 3 < f) : wWitnessExpectation f < 0 := by
  unfold wWitnessExpectation
  linarith

/-- Algebraic form of the photon-number expression (12). -/
noncomputable def averageCavityPhoton (a u₁ u₂ : ℝ) : ℝ :=
  (1 - Real.exp (-2 * a ^ 2)) * a ^ 2 * (u₁ ^ 2 + 2 * u₂ ^ 2) / (1 + Real.exp (-2 * a ^ 2))

theorem averageCavityPhoton_eq_at_zero_u (a : ℝ) : averageCavityPhoton a 0 0 = 0 := by
  unfold averageCavityPhoton
  ring

theorem averageCavityPhoton_zero_amplitude (u₁ u₂ : ℝ) : averageCavityPhoton 0 u₁ u₂ = 0 := by
  unfold averageCavityPhoton
  norm_num

end QatlibQuantumEntanglement.Papers.CqedEcsGhzW14
