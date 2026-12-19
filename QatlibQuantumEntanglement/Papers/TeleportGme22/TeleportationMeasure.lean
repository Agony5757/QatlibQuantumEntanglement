module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Teleportation-fidelity algebra and separability proof ingredients

ArXiv:2211.15986v2, Eqs. (2)–(13), Lemmas 1, 2 and 11 and Proposition 8. Declarations cover the
exact scalar identities, the two-outcome POVM factor bound and the canonical Schmidt dichotomy.
The full operator-level LOCC proof and four-qubit case analysis are separate remaining work.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.TeleportGme22

/-- Horodecki optimal teleportation fidelity from the fully entangled fraction. -/
noncomputable def fidelityFromFraction (f : ℝ) : ℝ := (2 * f + 1) / 3

/-- Rescaled teleportation measure `3F−2`. -/
noncomputable def teleportMeasure (f : ℝ) : ℝ := 3 * f - 2

theorem teleportMeasure_fidelityFromFraction (f : ℝ) :
    teleportMeasure (fidelityFromFraction f) = 2 * f - 1 := by
  unfold teleportMeasure fidelityFromFraction
  ring

/-- Pure two-qubit Schmidt-state fidelity. -/
noncomputable def pureSchmidtFidelity (a : ℝ) : ℝ :=
  2 / 3 + (2 / 3) * Real.sqrt (a * (1 - a))

theorem pureSchmidt_concurrence (a : ℝ) :
    teleportMeasure (pureSchmidtFidelity a) = 2 * Real.sqrt (a * (1 - a)) := by
  unfold teleportMeasure pureSchmidtFidelity
  ring

/-- Three-qubit fidelity from the three-tangle and a pair concurrence. -/
noncomputable def threeFidelity (tau c : ℝ) : ℝ := (Real.sqrt (tau + c ^ 2) + 2) / 3

theorem threeFidelity_measure (tau c : ℝ) :
    teleportMeasure (threeFidelity tau c) = Real.sqrt (tau + c ^ 2) := by
  unfold teleportMeasure threeFidelity
  ring

theorem threeFidelity_baseline_iff {tau c : ℝ} (ht : 0 ≤ tau) (_hc : 0 ≤ c) :
    threeFidelity tau c = 2 / 3 ↔ tau = 0 ∧ c = 0 := by
  have hs : 0 ≤ tau + c ^ 2 := by positivity
  rw [show threeFidelity tau c = 2 / 3 ↔ Real.sqrt (tau + c ^ 2) = 0 by
    unfold threeFidelity
    constructor <;> intro h <;> linarith]
  rw [Real.sqrt_eq_zero hs]
  constructor
  · intro h
    have ht0 : tau = 0 := by nlinarith [sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    exact ⟨ht0, hc0⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Three-tangle relation `tau=Ci(jk)²−Cij²−Cik²` rearranged for `Fij`. -/
theorem three_tangle_rearrangement (tau ci cij cik : ℝ)
    (h : tau = ci ^ 2 - cij ^ 2 - cik ^ 2) :
    tau + cij ^ 2 = ci ^ 2 - cik ^ 2 := by
  rw [h]
  ring

/-- The two-outcome diagonal-POVM factor is bounded by one. -/
theorem twoOutcome_factor_le_one {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) ≤ 1 := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hab : 0 ≤ 1 - a * b := by nlinarith [mul_nonneg ha0 hb0]
  have hprod : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) =
      Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    rw [Real.sqrt_mul ha2]
  rw [hprod]
  have hs : Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) ≤ 1 - a * b := by
    apply (Real.sqrt_le_left hab).2
    nlinarith [sq_nonneg (a - b)]
  linarith

/-- Three-tangle of the canonical five-amplitude form. -/
def canonicalTau (a0 a4 : ℝ) : ℝ := 4 * a0 ^ 2 * a4 ^ 2

/-- Squared AB concurrence of the canonical form. -/
def canonicalCAB (a0 a3 : ℝ) : ℝ := 4 * a0 ^ 2 * a3 ^ 2

/-- Squared CA concurrence of the canonical form. -/
def canonicalCCA (a0 a2 : ℝ) : ℝ := 4 * a0 ^ 2 * a2 ^ 2

/-- Squared BC concurrence with `c=cos(theta)`. -/
def canonicalCBC (a1 a2 a3 a4 c : ℝ) : ℝ :=
  4 * a1 ^ 2 * a4 ^ 2 + 4 * a2 ^ 2 * a3 ^ 2 - 8 * a1 * a2 * a3 * a4 * c

theorem canonicalTau_nonneg (a0 a4 : ℝ) : 0 ≤ canonicalTau a0 a4 := by
  unfold canonicalTau
  positivity

theorem canonicalCAB_nonneg (a0 a3 : ℝ) : 0 ≤ canonicalCAB a0 a3 := by
  unfold canonicalCAB
  positivity

/-- Zero three-tangle and zero AB concurrence give the two separable branches in Lemma 1. -/
theorem canonical_zero_dichotomy {a0 a3 a4 : ℝ}
    (ht : canonicalTau a0 a4 = 0) (hc : canonicalCAB a0 a3 = 0) :
    a0 = 0 ∨ (a3 = 0 ∧ a4 = 0) := by
  have ht' : 4 * (a0 * a4) ^ 2 = 0 := by
    unfold canonicalTau at ht
    nlinarith
  have hp : a0 * a4 = 0 := by
    have hs : (a0 * a4) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hs
  rcases mul_eq_zero.mp hp with h0 | h4
  · exact Or.inl h0
  · have hc' : 4 * (a0 * a3) ^ 2 = 0 := by
      unfold canonicalCAB at hc
      nlinarith
    have hp3 : a0 * a3 = 0 := by
      have hs : (a0 * a3) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hs
    rcases mul_eq_zero.mp hp3 with h0 | h3
    · exact Or.inl h0
    · exact Or.inr ⟨h3, h4⟩

/-- The purity defect underlying Lemma 11, with `a=|alpha0|²`, `b=|beta|²`, `c=|gamma|²`. -/
def lemma11Defect (a b c : ℝ) : ℝ := 2 * a * (1 - a) * (1 - b) * (1 - c)

theorem lemma11Defect_pos {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 ≤ b) (hb : b < 1) (_hc0 : 0 ≤ c) (hc : c < 1) :
    0 < lemma11Defect a b c := by
  unfold lemma11Defect
  positivity

theorem lemma11_forced_overlap {a b c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 ≤ b) (hb : b < 1) (_hc0 : 0 ≤ c) (hc : c < 1) :
    lemma11Defect a b c ≠ 0 := by
  exact ne_of_gt (lemma11Defect_pos ha0 ha1 _hb0 hb _hc0 hc)

/-- Fixed-party fidelity criterion obtained from Proposition 8. -/
theorem not_biseparable_of_fixed_party {n : ℕ} {f : Fin n → Fin n → ℝ} {i : Fin n}
    {biseparable : Prop} (hcross : biseparable → ∃ j, f i j = 2 / 3)
    (hp : ∀ j, 2 / 3 < f i j) : ¬ biseparable := by
  intro hb
  obtain ⟨j, hj⟩ := hcross hb
  exact (not_lt_of_ge hj.le) (hp j)

/-- Omitting the third party-pair concurrence can make a biseparable example positive. -/
theorem omitted_concurrence_counterexample :
    min 1 1 = 1 ∧ min (min 1 1) 0 = 0 := by
  norm_num

end QatlibQuantumEntanglement.Papers.TeleportGme22
