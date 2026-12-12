module

public import QatlibQuantumEntanglement.Papers.MultiMirror25.GhzMirror
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-qubit Bell-diagonal optimization

Jafarizadeh, Rezaee and Seyed Yagoobi, arXiv:quant-ph/0507035v2,
the two-qubit specialization of Eqs. (4-22)–(4-28) and §4's simplex minimum.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellDiag05

/-- A local qubit vector has unit squared norm in the stated basis. -/
def Normalized (u : Fin 2 → ℂ) : Prop :=
  Complex.normSq (u 0) + Complex.normSq (u 1) = 1

/-- The GHZ-plus product probability in Eq. (4-24) for two qubits. -/
noncomputable def bellPlusProbability (u v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0 * v 0 + u 1 * v 1) / 2

/-- The GHZ-minus product probability in Eq. (4-24) for two qubits. -/
noncomputable def bellMinusProbability (u v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0 * v 0 - u 1 * v 1) / 2

private theorem norm_mul_sum_sq_le_one (u v : Fin 2 → ℂ)
    (hu : Normalized u) (hv : Normalized v) :
    (‖u 0 * v 0‖ + ‖u 1 * v 1‖) ^ 2 ≤ 1 := by
  simp only [Normalized, Complex.normSq_eq_norm_sq] at hu hv
  have hprod : (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = 1 := by
    rw [hu, hv, one_mul]
  simp only [norm_mul]
  nlinarith [sq_nonneg (‖u 0‖ * ‖v 1‖ - ‖u 1‖ * ‖v 0‖)]

/-- Every normalized qubit product has either of these Bell probabilities
between zero and one half. -/
theorem bell_probabilities_bounds (u v : Fin 2 → ℂ) (hu : Normalized u) (hv : Normalized v) :
    (0 ≤ bellPlusProbability u v ∧ bellPlusProbability u v ≤ 1 / 2) ∧
    (0 ≤ bellMinusProbability u v ∧ bellMinusProbability u v ≤ 1 / 2) := by
  have hbound := norm_mul_sum_sq_le_one u v hu hv
  have hsum : 0 ≤ ‖u 0 * v 0‖ + ‖u 1 * v 1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hp := (sq_le_sq₀ (norm_nonneg (u 0 * v 0 + u 1 * v 1)) hsum).mpr
    (norm_add_le (u 0 * v 0) (u 1 * v 1))
  have hm := (sq_le_sq₀ (norm_nonneg (u 0 * v 0 - u 1 * v 1)) hsum).mpr
    (norm_sub_le (u 0 * v 0) (u 1 * v 1))
  refine ⟨⟨div_nonneg (Complex.normSq_nonneg _) (by norm_num), ?_⟩,
    ⟨div_nonneg (Complex.normSq_nonneg _) (by norm_num), ?_⟩⟩
  · rw [bellPlusProbability, Complex.normSq_eq_norm_sq]
    linarith [hp.trans hbound]
  · rw [bellMinusProbability, Complex.normSq_eq_norm_sq]
    linarith [hm.trans hbound]

/-- Objective (4-23) for the source's weights q₀₀=0, q₁₀=x and the
two remaining weights equal to (1−x)/2. -/
noncomputable def objective (x : ℝ) (u v : Fin 2 → ℂ) : ℝ :=
  ((1 - x) - (1 - x) * bellPlusProbability u v +
    (3 * x - 1) * bellMinusProbability u v) / 2

private def basisZero : Fin 2 → ℂ := ![1, 0]
private noncomputable def balanced : Fin 2 → ℂ := fun _ => (1 + Complex.I) / 2

private theorem basis_corner :
    Normalized basisZero ∧ bellPlusProbability basisZero basisZero = 1 / 2 ∧
      bellMinusProbability basisZero basisZero = 1 / 2 := by
  norm_num [Normalized, basisZero, bellPlusProbability, bellMinusProbability]

private theorem balanced_corner :
    Normalized balanced ∧ bellPlusProbability balanced balanced = 1 / 2 ∧
      bellMinusProbability balanced balanced = 0 := by
  norm_num [Normalized, balanced, bellPlusProbability, bellMinusProbability,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

/-- The exact two-qubit product minimum in the first coefficient interval. -/
theorem objective_min_first {x : ℝ} (hx : x ≤ 1 / 3) :
    IsLeast {r : ℝ | ∃ u v, Normalized u ∧ Normalized v ∧ r = objective x u v} (x / 2) := by
  obtain ⟨hu, hp, hm⟩ := basis_corner
  constructor
  · exact ⟨basisZero, basisZero, hu, hu, by rw [objective, hp, hm]; ring⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    obtain ⟨⟨_, hp⟩, ⟨_, hm⟩⟩ := bell_probabilities_bounds u v hu hv
    unfold objective
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 - x by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 - 3 * x by linarith)
    linarith

/-- The exact two-qubit product minimum in the second coefficient interval. -/
theorem objective_min_second {x : ℝ} (hlo : 1 / 3 ≤ x) (hhi : x ≤ 1) :
    IsLeast {r : ℝ | ∃ u v, Normalized u ∧ Normalized v ∧ r = objective x u v} ((1 - x) / 4) := by
  obtain ⟨hu, hp, hm⟩ := balanced_corner
  constructor
  · exact ⟨balanced, balanced, hu, hu, by rw [objective, hp, hm]; ring⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    obtain ⟨⟨_, hp⟩, ⟨hm, _⟩⟩ := bell_probabilities_bounds u v hu hv
    unfold objective
    have h₁ := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hhi)
    have h₂ := mul_nonneg (show 0 ≤ 3 * x - 1 by linarith) hm
    linarith

end QatlibQuantumEntanglement.Papers.BellDiag05
