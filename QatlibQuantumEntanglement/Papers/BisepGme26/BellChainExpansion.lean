module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GME activation from biseparable copies: Bell-chain expansions

ArXiv:2601.16840v1, Propositions 1–3 and Eqs. (5)–(12). The GHZ-type Bell-pair chains,
the parity projections, the post-measurement weights of Eq. (6) and the success
probability of Eq. (10) are proved exactly. Distillation, teleportation and the
operator-level biseparability classification remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BisepGme26

/-- Schmidt-form pair amplitude: `a` when both bits are 0, `b` when both are 1, zero otherwise. -/
def pairAmplitude (a b : ℝ) (x y : Fin 2) : ℝ :=
  if x = y then (if x = 0 then a else b) else 0

@[simp] theorem pairAmplitude_00 (a b : ℝ) : pairAmplitude a b 0 0 = a := by simp [pairAmplitude]

@[simp] theorem pairAmplitude_11 (a b : ℝ) : pairAmplitude a b 1 1 = b := by simp [pairAmplitude]

@[simp] theorem pairAmplitude_01 (a b : ℝ) : pairAmplitude a b 0 1 = 0 := by simp [pairAmplitude]

@[simp] theorem pairAmplitude_10 (a b : ℝ) : pairAmplitude a b 1 0 = 0 := by simp [pairAmplitude]

/-- Amplitude of the two-pair chain of Eq. (7) on bits `(A, B₁, B₂, C)`. -/
def chainAmplitude3 (a b : ℝ) (x y₁ y₂ z : Fin 2) : ℝ :=
  pairAmplitude a b x y₁ * pairAmplitude a b y₂ z

/-- Amplitude of the three-pair chain of Eq. (12) on bits `(A, B₁, B₂, C₁, C₂, D)`. -/
def chainAmplitude4 (a b : ℝ) (x y₁ y₂ z₁ z₂ w : Fin 2) : ℝ :=
  pairAmplitude a b x y₁ * pairAmplitude a b y₂ z₁ * pairAmplitude a b z₂ w

/-- The two-pair chain is supported on `x = B₁` and `B₂ = C`. -/
theorem chainAmplitude3_eq (a b : ℝ) (x y₁ y₂ z : Fin 2) :
    chainAmplitude3 a b x y₁ y₂ z =
      if x = y₁ ∧ y₂ = z then (if x = 0 then a else b) * (if y₂ = 0 then a else b) else 0 := by
  unfold chainAmplitude3 pairAmplitude
  by_cases h1 : x = y₁ <;> by_cases h2 : y₂ = z <;> simp [h1, h2]

/-- The two-pair chain vanishes off its support. -/
theorem chainAmplitude3_support (a b : ℝ) (x y₁ y₂ z : Fin 2) (h : ¬ (x = y₁ ∧ y₂ = z)) :
    chainAmplitude3 a b x y₁ y₂ z = 0 := by
  rw [chainAmplitude3_eq]
  simp [h]

/-- The four nonzero amplitudes of Eq. (7) are `a², ab, ab, b²`. -/
theorem chainAmplitude3_terms (a b : ℝ) :
    chainAmplitude3 a b 0 0 0 0 = a * a ∧ chainAmplitude3 a b 0 0 1 1 = a * b ∧
      chainAmplitude3 a b 1 1 0 0 = b * a ∧ chainAmplitude3 a b 1 1 1 1 = b * b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [chainAmplitude3, pairAmplitude_00, pairAmplitude_11]

/-- After Bob's parity projector `P₁` clicks, only `a²|000⟩` and `b²|111⟩` survive (text after Eq. (7)). -/
theorem chainAmplitude3_afterParity (a b : ℝ) (x y z : Fin 2) :
    chainAmplitude3 a b x y y z =
      if x = y ∧ y = z then (if y = 0 then a * a else b * b) else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [chainAmplitude3]

/-- Unnormalized amplitude after Bob's `P₁` click and a `|+⟩` outcome on his first qubit. -/
theorem plusOutcome_afterParity (a b : ℝ) (x y z : Fin 2) :
    (1 / Real.sqrt 2) * chainAmplitude3 a b x y y z =
      (if x = y ∧ y = z then (if y = 0 then a * a else b * b) else 0) / Real.sqrt 2 := by
  rw [chainAmplitude3_afterParity]
  split_ifs <;> ring

/-- The three-pair chain is supported on `A = B₁`, `B₂ = C₁` and `C₂ = D`. -/
theorem chainAmplitude4_eq (a b : ℝ) (x y₁ y₂ z₁ z₂ w : Fin 2) :
    chainAmplitude4 a b x y₁ y₂ z₁ z₂ w =
      if x = y₁ ∧ y₂ = z₁ ∧ z₂ = w then
        (if x = 0 then a else b) * (if y₂ = 0 then a else b) * (if z₂ = 0 then a else b) else 0 := by
  unfold chainAmplitude4 pairAmplitude
  by_cases h1 : x = y₁ <;> by_cases h2 : y₂ = z₁ <;> by_cases h3 : z₂ = w <;>
    simp [h1, h2, h3]

/-- The eight nonzero amplitudes of Eq. (12) are `a³, a²b, a²b, ab², ab², ab², b³`. -/
theorem chainAmplitude4_terms (a b : ℝ) :
    chainAmplitude4 a b 0 0 0 0 0 0 = a ^ 3 ∧
      chainAmplitude4 a b 0 0 0 0 1 1 = a * a * b ∧
      chainAmplitude4 a b 0 0 1 1 0 0 = a * a * b ∧
      chainAmplitude4 a b 0 0 1 1 1 1 = a * b * b ∧
      chainAmplitude4 a b 1 1 0 0 0 0 = a * a * b ∧
      chainAmplitude4 a b 1 1 0 0 1 1 = a * b * b ∧
      chainAmplitude4 a b 1 1 1 1 0 0 = a * b * b ∧
      chainAmplitude4 a b 1 1 1 1 1 1 = b ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [chainAmplitude4, pairAmplitude_00, pairAmplitude_11] <;> ring

/-- Bob's parity projector `P₁` leaves the four terms quoted after Eq. (12). -/
theorem chainAmplitude4_afterBobParity (a b : ℝ) (x y z₁ z₂ w : Fin 2) :
    chainAmplitude4 a b x y y z₁ z₂ w =
      if x = y ∧ y = z₁ ∧ z₂ = w then
        (if x = 0 then a else b) * (if z₁ = 0 then a else b) * (if z₂ = 0 then a else b) else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z₁ <;> fin_cases z₂ <;> fin_cases w <;>
    simp [chainAmplitude4]

/-- After Bob's and Charlie's parity projectors, only `a³|000000⟩` and `b³|111111⟩` survive. -/
theorem chainAmplitude4_afterBothParities (a b : ℝ) (x y z w : Fin 2) :
    chainAmplitude4 a b x y y z z w =
      if x = y ∧ y = z ∧ z = w then (if x = 0 then a ^ 3 else b ^ 3) else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [chainAmplitude4] <;> ring

/-- Unnormalized amplitude of the four-party GHZ-type state after both `|+⟩` outcomes. -/
theorem fourPartyGhz_afterPlusOutcomes (a b : ℝ) (x y z w : Fin 2) :
    (1 / Real.sqrt 2) ^ 2 * chainAmplitude4 a b x y y z z w =
      (if x = y ∧ y = z ∧ z = w then (if x = 0 then a ^ 3 else b ^ 3) else 0) / 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [one_div_pow, hs]
  rw [chainAmplitude4_afterBothParities, h]
  split_ifs <;> ring

/-- Outcome `|0⟩` of Charlie's computational-basis measurement: Eq. (6) with its weights. -/
theorem eq6_outcomeProbability (p : ℝ) : p * 1 + (1 - p) * (1 / 2) = (1 + p) / 2 := by
  ring

/-- Both post-measurement weights of Eq. (6) are positive when `0 < p < 1`. -/
theorem eq6_weights_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < p ∧ 0 < (1 - p) / 2 :=
  ⟨h0, by linarith⟩

/-- The printed unweighted `ρ̃ = |ϕ⁺⟩⟨ϕ⁺| + |10⟩⟨10|` has trace two, which differs from the
outcome probability for `0 < p < 1`. -/
theorem eq6_printedTrace_ne {p : ℝ} (h1 : p < 1) : (1 : ℝ) + 1 ≠ p + (1 - p) / 2 := by
  intro h
  linarith

/-- Success probability of Eq. (10) after `n` independent trials. -/
def successProbability (n : ℕ) (p : ℝ) : ℝ := 1 - (1 - p) ^ n

/-- The success probability is `p` times the geometric sum of the failure weights. -/
theorem successProbability_eq_sum {p : ℝ} (hp : p ≠ 0) (n : ℕ) :
    successProbability n p = p * ∑ k ∈ Finset.range n, (1 - p) ^ k := by
  have h1 : (1 - p : ℝ) ≠ 1 := by
    intro h
    apply hp
    linarith
  unfold successProbability
  rw [geom_sum_eq h1]
  field_simp
  ring

/-- The success probability satisfies the trial-by-trial recurrence `Pₙ₊₁ = Pₙ + (1 − Pₙ) p`. -/
theorem successProbability_recurrence (n : ℕ) (p : ℝ) :
    successProbability (n + 1) p =
      successProbability n p + (1 - successProbability n p) * p := by
  unfold successProbability
  ring

/-- The success probability is nondecreasing in the number of trials for `0 ≤ p ≤ 1`. -/
theorem successProbability_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    successProbability n p ≤ successProbability (n + 1) p := by
  unfold successProbability
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ (1 - p) ^ n := pow_nonneg h1 n
  have h3 : (1 - p) ^ (n + 1) = (1 - p) ^ n * (1 - p) := by ring
  have h4 : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n := by
    rw [h3]
    nlinarith
  linarith

/-- The success probability never exceeds one. -/
theorem successProbability_le_one {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    successProbability n p ≤ 1 := by
  unfold successProbability
  have h1 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  linarith

end QatlibQuantumEntanglement.Papers.BisepGme26
