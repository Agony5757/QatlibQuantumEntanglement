module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The error subspace and the three-site star score

Chen, Yu, and Oh, arXiv:0903.3318v1, Eqs. (3)–(5) and (9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GraphError09

open Matrix

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

/-- The tolerated error-space projector in orthonormal graph-basis coordinates. -/
def tolerated (C : Finset I) : Matrix I I ℂ :=
  diagonal (fun i => if i ∈ C then 1 else 0)

/-- Kraus output density in graph-basis coordinates. The columns are the
unnormalized images of the original ket under individual Kraus operators. -/
def outputDensity (v : K → I → ℂ) : Matrix I I ℂ :=
  ∑ k, vecMulVec (v k) (fun i => star (v k i))

/-- Every Kraus image supported on the tolerated error basis contributes
its entire weight to the graph-basis projector in Eq. (3). -/
theorem tolerated_outputDensity (C : Finset I) (v : K → I → ℂ)
    (hs : ∀ k i, i ∉ C → v k i = 0) :
    tolerated C * outputDensity v = outputDensity v := by
  ext i j
  rw [tolerated, diagonal_mul]
  by_cases hi : i ∈ C
  · simp [hi]
  · simp [hi, outputDensity, Matrix.sum_apply, vecMulVec_apply, hs _ _ hi]

/-- Trace preservation gives unit acceptance for the tolerated graph-basis
projector when the Kraus contribution has the required support. -/
theorem tolerated_expectation (C : Finset I) (v : K → I → ℂ)
    (hs : ∀ k i, i ∉ C → v k i = 0) (hn : (outputDensity v).trace = 1) :
    (tolerated C * outputDensity v).trace = 1 := by
  rw [tolerated_outputDensity C v hs, hn]

/-- The signed three-site star expression of Eq. (4). -/
noncomputable def starScore (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ) : ℝ :=
  (1 + x₁*z₂*z₃ + z₁*x₂ + z₁*x₃ + y₁*y₂*z₃ + y₁*z₂*y₃ + x₂*x₃ - x₁*y₂*y₃) / 8

private theorem outcome_mul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private theorem mermin_le (s t u : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hu : u = 1 ∨ u = -1) : s + t + u - s*t*u ≤ 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num

/-- Any deterministic local assignment to the nine star observables has
score at most three quarters. -/
theorem starScore_le (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ)
    (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) (hx₃ : x₃ = 1 ∨ x₃ = -1)
    (hy₁ : y₁ = 1 ∨ y₁ = -1) (hy₂ : y₂ = 1 ∨ y₂ = -1) (hy₃ : y₃ = 1 ∨ y₃ = -1)
    (hz₁ : z₁ = 1 ∨ z₁ = -1) (hz₂ : z₂ = 1 ∨ z₂ = -1) (hz₃ : z₃ = 1 ∨ z₃ = -1) :
    starScore x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ ≤ 3 / 4 := by
  let s := x₁*z₂*z₃
  let t := y₁*y₂*z₃
  let u := y₁*z₂*y₃
  have hm := mermin_le s t u (outcome_mul (outcome_mul hx₁ hz₂) hz₃)
    (outcome_mul (outcome_mul hy₁ hy₂) hz₃) (outcome_mul (outcome_mul hy₁ hz₂) hy₃)
  have square (x : ℝ) (hx : x = 1 ∨ x = -1) : x*x = 1 := by
    rcases hx with rfl | rfl <;> norm_num
  have hprod : s*t*u = x₁*y₂*y₃ := by
    calc
      s*t*u = x₁*y₂*y₃ * (y₁*y₁) * (z₂*z₂) * (z₃*z₃) := by dsimp [s,t,u]; ring
      _ = _ := by rw [square _ hy₁, square _ hz₂, square _ hz₃]; ring
  rw [hprod] at hm
  have hrest : 1 + z₁*x₂ + z₁*x₃ + x₂*x₃ ≤ 4 := by
    have hle {x : ℝ} (h : x = 1 ∨ x = -1) : x ≤ 1 := by
      rcases h with rfl | rfl <;> norm_num
    linarith [hle (outcome_mul hz₁ hx₂), hle (outcome_mul hz₁ hx₃), hle (outcome_mul hx₂ hx₃)]
  dsimp [s,t,u] at hm
  unfold starScore
  linarith

/-- The all-positive local assignment realizes the three-quarter bound. -/
theorem starScore_attained : starScore 1 1 1 1 1 1 1 1 1 = 3 / 4 := by
  norm_num [starScore]

end QatlibQuantumEntanglement.Papers.GraphError09
