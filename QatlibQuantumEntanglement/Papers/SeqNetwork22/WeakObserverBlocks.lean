module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kraus and block identities for one weak observer

ArXiv:2212.14325v1, Eqs. (14)–(19), for an orthogonal two-outcome
measurement at one fixed setting.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SeqNetwork22

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A real linear combination of the two sequential-observer projectors. -/
noncomputable def kraus (r s : ℝ) (P Q : Matrix I I ℂ) : Matrix I I ℂ := r • P + s • Q

omit [DecidableEq I] in
private theorem kraus_square (r s : ℝ) (P Q : Matrix I I ℂ)
    (hp : P * P = P) (hq : Q * Q = Q) (hpq : P * Q = 0) (hqp : Q * P = 0) :
    kraus r s P Q * kraus r s P Q = r ^ 2 • P + s ^ 2 • Q := by
  rw [kraus, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hp, hq, hpq, hqp, smul_zero]
  module

/-- Squaring the two Kraus operators gives the soft measurement effects in
(14). Their sum is the identity under completeness of the original projectors. -/
theorem effects_complete (strength : ℝ) (hstrength₀ : -1 ≤ strength) (hstrength₁ : strength ≤ 1)
    (P Q : Matrix I I ℂ) (hp : P * P = P) (hq : Q * Q = Q)
    (hpq : P * Q = 0) (hqp : Q * P = 0) (hcomp : P + Q = 1) :
    let r := Real.sqrt ((1 + strength) / 2)
    let s := Real.sqrt ((1 - strength) / 2)
    (kraus r s P Q * kraus r s P Q =
      ((1 + strength) / 2 : ℝ) • P + ((1 - strength) / 2 : ℝ) • Q) ∧
    (kraus r s P Q * kraus r s P Q + kraus s r P Q * kraus s r P Q = 1) := by
  have hr := Real.sq_sqrt (show 0 ≤ (1 + strength) / 2 by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ (1 - strength) / 2 by linarith)
  dsimp
  simp only [kraus_square _ _ P Q hp hq hpq hqp, hr, hs]
  refine ⟨True.intro, ?_⟩
  rw [← hcomp]
  module

omit [DecidableEq I] in
/-- Summing the two Kraus branches preserves the diagonal blocks and
multiplies each off-diagonal block by the same coefficient. -/
theorem channel_block_formula (strength : ℝ) (hstrength₀ : -1 ≤ strength) (hstrength₁ : strength ≤ 1)
    (P Q ρ : Matrix I I ℂ) :
    let r := Real.sqrt ((1 + strength) / 2)
    let s := Real.sqrt ((1 - strength) / 2)
    kraus r s P Q * ρ * kraus r s P Q + kraus s r P Q * ρ * kraus s r P Q =
      P * ρ * P + Q * ρ * Q + (2 * r * s) • (P * ρ * Q + Q * ρ * P) := by
  let r := Real.sqrt ((1 + strength) / 2)
  let s := Real.sqrt ((1 - strength) / 2)
  have hrs : r * r + s * s = 1 := by
    have hr := Real.sq_sqrt (show 0 ≤ (1 + strength) / 2 by linarith)
    have hs := Real.sq_sqrt (show 0 ≤ (1 - strength) / 2 by linarith)
    dsimp [r, s]
    nlinarith only [hr, hs]
  change kraus r s P Q * ρ * kraus r s P Q + kraus s r P Q * ρ * kraus s r P Q = _
  simp only [kraus, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul]
  calc
    _ = (r * r + s * s) • (P * ρ * P) + (r * r + s * s) • (Q * ρ * Q) +
      (2 * r * s) • (P * ρ * Q + Q * ρ * P) := by module
    _ = _ := by rw [hrs, one_smul, one_smul, smul_add]

omit [Fintype I] [DecidableEq I] in
/-- The residual off-diagonal coefficient is the positive square root of
one minus the squared measurement sharpness. -/
theorem coherence_factor (strength : ℝ) (hstrength₀ : -1 ≤ strength) (hstrength₁ : strength ≤ 1) :
    2 * Real.sqrt ((1 + strength) / 2) * Real.sqrt ((1 - strength) / 2) = Real.sqrt (1 - strength ^ 2) := by
  have hr : 0 ≤ (1 + strength) / 2 := by linarith
  have hs : 0 ≤ (1 - strength) / 2 := by linarith
  have hrad : 0 ≤ 1 - strength ^ 2 := by
    nlinarith only [mul_nonneg hr hs]
  apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hs, Real.sq_sqrt hrad]
  ring

end QatlibQuantumEntanglement.Papers.SeqNetwork22
