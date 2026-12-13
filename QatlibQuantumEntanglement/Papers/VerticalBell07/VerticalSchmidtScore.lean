module

public import QatlibQuantumEntanglement.Papers.NessBell20.XStateChshParameters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An attaining Schmidt strategy for vertical local measurements

Xiang and Xiong, arXiv:0711.0087v1, Eqs. (5)–(9) and (15).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.VerticalBell07

open Real Matrix
open QatlibQuantumEntanglement.Papers.NessBell20
open QatlibQuantumEntanglement.Papers.FullBloch25

/-- The three-dimensional X axis and Z axis are the fixed local directions. -/
def axisX : Fin 3 → ℝ := ![1,0,0]
def axisZ : Fin 3 → ℝ := ![0,0,1]

/-- The source's two Bob vectors, obtained by the two signed bisectors. -/
noncomputable def bob (k : Bool) : Fin 3 → ℝ :=
  ![(if k then 1 else -1) * sqrt 2 / 2, 0, -(sqrt 2 / 2)]

/-- These four directions are unit, and each local pair is orthogonal. -/
theorem vertical_axes :
    (∑ i, axisX i ^ 2) = 1 ∧ (∑ i, axisZ i ^ 2) = 1 ∧
    (∑ i, bob false i ^ 2) = 1 ∧ (∑ i, bob true i ^ 2) = 1 ∧
    (∑ i, axisX i * axisZ i) = 0 ∧ (∑ i, bob false i * bob true i) = 0 := by
  have h : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  norm_num [axisX, axisZ, bob, Fin.sum_univ_three]
  exact ⟨by nlinarith, by nlinarith, by ring⟩

/-- The actual four vertical correlators for the opposite-z Schmidt
state with relative phase π in the paper's chosen basis. -/
noncomputable def score (θ : ℝ) : ℝ :=
  let c := cos (θ/2)
  let s := sin (θ/2)
  let observe := NessBell20.correlation 0 (c^2) (s^2) 0 0 (-(c*s))
  observe axisZ (bob false) + observe axisZ (bob true) +
    observe axisX (bob false) - observe axisX (bob true)

/-- Substitution into the actual Cartesian trace gives the displayed
attaining curve √2(1+sin θ). -/
theorem score_eq (θ : ℝ) : score θ = sqrt 2 * (1 + sin θ) := by
  simp only [score, NessBell20.correlation_eq]
  norm_num [axisX, axisZ, bob]
  have hc := sin_sq_add_cos_sq (θ/2)
  have hs := sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at hs
  linear_combination sqrt 2 * hc - sqrt 2 * hs

/-- The explicit vertical scheme violates two exactly beyond the
concurrence threshold √2−1. -/
theorem score_violation_iff (θ : ℝ) : 2 < score θ ↔ sqrt 2 - 1 < sin θ := by
  rw [score_eq]
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hp : 0 < sqrt 2 := sqrt_pos.2 (by norm_num)
  have h : 2 < sqrt 2 * (1 + sin θ) ↔ sqrt 2 * sqrt 2 < sqrt 2 * (1 + sin θ) := by
    rw [← pow_two, hs]
  rw [h, mul_lt_mul_iff_right₀ hp]
  constructor <;> intro hh <;> linarith

end QatlibQuantumEntanglement.Papers.VerticalBell07
