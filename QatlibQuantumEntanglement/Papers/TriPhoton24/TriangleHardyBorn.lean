module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal Hardy triangle Born probabilities and printed Eq. (12) counterexample

ArXiv:2410.06860v1, p. 3, Eqs. (10)–(12).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TriPhoton24

/-- Unnormalized two-qubit Hardy state `sin θ |11⟩ + cos θ (|01⟩ + |10⟩)` from Eq. (10),
indexed by `(00, 01, 10, 11)`. -/
noncomputable def hardyUnnorm (θ : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.cos θ
  | 2 => Real.cos θ
  | 3 => Real.sin θ

/-- Squared norm `1 + cos² θ` of `hardyUnnorm θ`. -/
noncomputable def hardyNormSq (θ : ℝ) : ℝ :=
  1 + (Real.cos θ) ^ 2

/-- Normalization denominator `1 + cos² θ` is strictly positive. -/
theorem hardyNormSq_pos (θ : ℝ) : 0 < hardyNormSq θ := by
  unfold hardyNormSq
  positivity

/-- Real inner product of two 4-component state vectors. -/
def inner4 (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Product vector `|w₀⟩ ⊗ |1⟩` with `|w₀⟩ = sin θ |0⟩ - cos θ |1⟩` from Eq. (11). -/
noncomputable def vecW0One (θ : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.sin θ
  | 2 => 0
  | 3 => -Real.cos θ

/-- Product vector `|1⟩ ⊗ |w₀⟩` from Eq. (11). -/
noncomputable def vecOneW0 (θ : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => Real.sin θ
  | 3 => -Real.cos θ

/-- Product vector `|w₀⟩ ⊗ |w₀⟩` from Eq. (11). -/
noncomputable def vecW0W0 (θ : ℝ) : Fin 4 → ℝ
  | 0 => (Real.sin θ) ^ 2
  | 1 => -Real.sin θ * Real.cos θ
  | 2 => -Real.sin θ * Real.cos θ
  | 3 => (Real.cos θ) ^ 2

/-- The three Hardy zero-probability amplitudes in Eq. (12) vanish identically. -/
theorem hardy_zero_amplitudes (θ : ℝ) :
    hardyUnnorm θ 0 = 0 ∧
      inner4 (vecW0One θ) (hardyUnnorm θ) = 0 ∧
      inner4 (vecOneW0 θ) (hardyUnnorm θ) = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [inner4, vecW0One, vecOneW0, hardyUnnorm] <;> ring

/-- Exact Born probability `⟨w₀ w₀ | ρ_AB | w₀ w₀⟩ = |⟨w₀ w₀ | ψ_θ⟩|²` for Eq. (12). -/
noncomputable def bornProbW0W0 (θ : ℝ) : ℝ :=
  (inner4 (vecW0W0 θ) (hardyUnnorm θ)) ^ 2 / hardyNormSq θ

/-- Exact closed form `cos⁴ θ sin² θ / (1 + cos² θ)` for `p(0,0 | 0,0)`. -/
theorem bornProbW0W0_eq (θ : ℝ) :
    bornProbW0W0 θ = (Real.cos θ) ^ 4 * (Real.sin θ) ^ 2 / (1 + (Real.cos θ) ^ 2) := by
  simp only [bornProbW0W0, inner4, vecW0W0, hardyUnnorm, hardyNormSq]
  ring

/-- At `θ = π / 4`, the true Born probability is `1 / 12`, whereas the printed
expression `|⟨w₀ w₀ | ρ_AB | w₀ w₀⟩|²` in Eq. (12) evaluates to `1 / 144 ≠ 1 / 12`. -/
theorem printed_eq12_counterexample :
    bornProbW0W0 (Real.pi / 4) = (1 / 12 : ℝ) ∧
      (bornProbW0W0 (Real.pi / 4)) ^ 2 ≠ bornProbW0W0 (Real.pi / 4) := by
  have hval : bornProbW0W0 (Real.pi / 4) = (1 / 12 : ℝ) := by
    rw [bornProbW0W0_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h4 : (Real.sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) := by
      have : (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 / 16 := by ring
      rw [this, hsq]
      norm_num
    have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      have : (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2) ^ 2 / 4 := by ring
      rw [this, hsq]
      norm_num
    rw [h4, h2]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

end QatlibQuantumEntanglement.Papers.TriPhoton24
