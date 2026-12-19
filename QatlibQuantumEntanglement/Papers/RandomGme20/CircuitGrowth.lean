module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Random-circuit gate counts, participation ratio and the weak-measurement GHZ profile

ArXiv:2003.12546v2, Secs. II, VI and VII. The exact GHZ result is expressed through the two Schmidt
probabilities of either conditional post-measurement state; this formulation is uniform in the
number of qubits. Numerical circuit-growth fits are outside these declarations.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.RandomGme20

/-- Number of gates in two staggered nearest-neighbor layers for `N=2k`. -/
theorem short_range_gate_count (k : ℕ) : k + (k - 1) = 2 * k - 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.mul_succ]
    rw [Nat.two_mul]
    ac_rfl

/-- The quasi-long-range star has `N−1` edges, hence `N` vertices including the center. -/
theorem star_gate_count (n : ℕ) (hn : 1 ≤ n) : (n - 1) + 1 = n := Nat.sub_add_cancel hn

/-- Number of unordered pairs in the complete long-range graph. -/
def completeGateCount (n : ℕ) : ℕ := n * (n - 1) / 2

theorem gate_counts_n12 :
    6 + (6 - 1) = 11 ∧ 12 - 1 = 11 ∧ completeGateCount 12 = 66 := by
  norm_num [completeGateCount]

/-- Participation ratio written in Born probabilities, `I=(Σᵢ pᵢ²)⁻¹`. -/
noncomputable def participationRatio {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (p i) ^ 2)⁻¹

/-- A uniform Born distribution over `n` outcomes has participation ratio `n`. -/
theorem participationRatio_uniform (n : ℕ) (hn : 0 < n) :
    participationRatio (fun _ : Fin n => 1 / (n : ℝ)) = n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [participationRatio, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A distribution localized at one basis vector has participation ratio one. -/
theorem participationRatio_localized {n : ℕ} (k : Fin n) :
    participationRatio (Pi.single k 1) = 1 := by
  classical
  simp [participationRatio, Pi.single_apply]

/-- The zero-branch Schmidt probability after the `+` weak outcome. -/
noncomputable def weakPlusZero (lambda : ℝ) : ℝ :=
  (1 + lambda) ^ 2 / (2 * (1 + lambda ^ 2))

/-- The one-branch Schmidt probability after the `+` weak outcome. -/
noncomputable def weakPlusOne (lambda : ℝ) : ℝ :=
  (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2))

theorem weak_denominator_pos (lambda : ℝ) : 0 < 2 * (1 + lambda ^ 2) := by
  positivity

theorem weakPlus_probabilities_sum (lambda : ℝ) :
    weakPlusZero lambda + weakPlusOne lambda = 1 := by
  unfold weakPlusZero weakPlusOne
  field_simp [(weak_denominator_pos lambda).ne']
  ring

/-- GGM of a two-branch GHZ state from its one-body Schmidt probabilities. -/
noncomputable def twoBranchGGM (p q : ℝ) : ℝ := 1 - max p q

theorem weakPlusOne_le_zero {lambda : ℝ} (h0 : 0 ≤ lambda) :
    weakPlusOne lambda ≤ weakPlusZero lambda := by
  unfold weakPlusOne weakPlusZero
  apply (div_le_div_iff_of_pos_right (weak_denominator_pos lambda)).2
  nlinarith

/-- Exact Eq. (6) for the `+` outcome and `0≤lambda≤1`. -/
theorem weak_ghz_ggm_plus {lambda : ℝ} (h0 : 0 ≤ lambda) :
    twoBranchGGM (weakPlusZero lambda) (weakPlusOne lambda) =
      (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2)) := by
  rw [twoBranchGGM, max_eq_left (weakPlusOne_le_zero h0)]
  unfold weakPlusZero
  field_simp [(weak_denominator_pos lambda).ne']
  ring

/-- The `−` outcome interchanges the two Schmidt probabilities. -/
theorem weak_ghz_ggm_minus {lambda : ℝ} (h0 : 0 ≤ lambda) :
    twoBranchGGM (weakPlusOne lambda) (weakPlusZero lambda) =
      (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2)) := by
  rw [twoBranchGGM, max_eq_right (weakPlusOne_le_zero h0)]
  unfold weakPlusZero
  field_simp [(weak_denominator_pos lambda).ne']
  ring

/-- The weak outcome probabilities already give the Kraus completeness identity. -/
theorem weak_kraus_completeness (lambda : ℝ) :
    ((1 + lambda) ^ 2 + (1 - lambda) ^ 2) / (2 * (1 + lambda ^ 2)) = 1 := by
  field_simp [(weak_denominator_pos lambda).ne']
  ring

theorem weak_ghz_at_zero :
    (1 - (0 : ℝ)) ^ 2 / (2 * (1 + (0 : ℝ) ^ 2)) = 1 / 2 := by
  norm_num

theorem weak_ghz_at_one :
    (1 - (1 : ℝ)) ^ 2 / (2 * (1 + (1 : ℝ) ^ 2)) = 0 := by
  norm_num

theorem weak_ghz_ggm_nonneg (lambda : ℝ) :
    0 ≤ (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2)) := by
  positivity

theorem weak_ghz_ggm_pos {lambda : ℝ} (h : lambda ≠ 1) :
    0 < (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2)) := by
  have hs : 0 < (1 - lambda) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
  exact div_pos hs (weak_denominator_pos lambda)

theorem weak_ghz_ggm_le_half {lambda : ℝ} (h0 : 0 ≤ lambda) :
    (1 - lambda) ^ 2 / (2 * (1 + lambda ^ 2)) ≤ 1 / 2 := by
  apply (div_le_iff₀ (weak_denominator_pos lambda)).2
  nlinarith [sq_nonneg lambda]

end QatlibQuantumEntanglement.Papers.RandomGme20
