module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilted logical operator and codeword amplitudes for the five-qubit code

ArXiv:2409.01987v1, the `[[5, 1, 3]]` self-test argument following Theorem 2: the tilted
projector condition forces `a / b = cot θ`, hence `a = cos θ`, `b = sin θ` on `[0, π/2]`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QecSelfHard24

open Matrix

/-- Logical operator `X̃` as the two-by-two Pauli matrix. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Logical operator `Z̃` as the two-by-two Pauli matrix. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Tilted logical operator `P̃ = cos (2θ) Z̃ + sin (2θ) X̃`. -/
noncomputable def tiltedOp (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (2 * θ) • pauliZ + Real.sin (2 * θ) • pauliX

/-- Pauli relations `X̃² = Z̃² = 1` and `X̃ Z̃ = - Z̃ X̃` for the logical operators. -/
theorem pauli_relations :
    pauliX * pauliX = 1 ∧ pauliZ * pauliZ = 1 ∧ pauliX * pauliZ = -(pauliZ * pauliX) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

/-- With `Z̃² = X̃² = 1` and `{X̃, Z̃} = 0`, the tilted operator is a projector. -/
theorem tiltedOp_sq (θ : ℝ) : tiltedOp θ * tiltedOp θ = 1 := by
  ext x y
  simp only [tiltedOp, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;>
    simp [pauliX, pauliZ] <;> (try linear_combination Complex.cos_sq_add_sin_sq _) <;> ring

/-- Fixed-point equation of the tilted projector: a nontrivial codeword amplitude pair
satisfies `a sin θ = b cos θ`, i.e. `a / b = cot θ` for `sin (2θ) ≠ 0`. -/
theorem tilted_ratio (a b θ : ℝ) (hθ : Real.sin (2 * θ) ≠ 0)
    (h : a * Real.sin (2 * θ) = (1 + Real.cos (2 * θ)) * b) :
    a * Real.sin θ = b * Real.cos θ := by
  have hcos : Real.cos θ ≠ 0 := by
    intro hc
    apply hθ
    rw [Real.sin_two_mul, hc]
    ring
  rw [Real.sin_two_mul, Real.cos_two_mul] at h
  apply mul_right_cancel₀ (show (2 * Real.cos θ : ℝ) ≠ 0 by positivity)
  calc (a * Real.sin θ) * (2 * Real.cos θ) = a * (2 * Real.sin θ * Real.cos θ) := by ring
    _ = 2 * Real.cos θ ^ 2 * b := by linarith
    _ = b * Real.cos θ * (2 * Real.cos θ) := by ring

/-- With `a² + b² = 1` and `b ≥ 0` on `θ ∈ (0, π/2)`, the tilted fixed-point equations force the
codeword amplitudes `a = cos θ`, `b = sin θ`. -/
theorem tilted_forces_codeword (a b θ : ℝ) (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1)
    (h : a * Real.sin (2 * θ) = (1 + Real.cos (2 * θ)) * b) :
    a = Real.cos θ ∧ b = Real.sin θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2sin : Real.sin (2 * θ) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hθ0]) (by nlinarith [hθ]))
  have hr : a * Real.sin θ = b * Real.cos θ := tilted_ratio a b θ h2sin h
  have hbpos : 0 < b := by
    by_contra hb0
    push Not at hb0
    have hbz : b = 0 := le_antisymm hb0 hb
    rw [hbz, zero_mul] at hr
    rw [hbz] at hn
    have ha : a = 0 := by
      rcases mul_eq_zero.mp hr with h | h
      · exact h
      · exact absurd h (ne_of_gt hsin)
    rw [ha] at hn
    norm_num at hn
  have ha : a = b * Real.cos θ / Real.sin θ := by
    field_simp
    linarith
  have ha' : a ^ 2 = b ^ 2 * (Real.cos θ ^ 2 / Real.sin θ ^ 2) := by
    rw [ha, mul_div_assoc]
    ring
  have hkey : b ^ 2 * (Real.cos θ ^ 2 / Real.sin θ ^ 2 + 1) = 1 := by
    rw [mul_add, mul_one, ← ha']
    exact hn
  have hsin2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hb2 : b ^ 2 = Real.sin θ ^ 2 := by
    have hmul : b ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = Real.sin θ ^ 2 := by
      calc b ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) =
          b ^ 2 * (Real.cos θ ^ 2 / Real.sin θ ^ 2 + 1) * Real.sin θ ^ 2 := by
            field_simp
            ring
        _ = 1 * Real.sin θ ^ 2 := by rw [hkey]
        _ = Real.sin θ ^ 2 := one_mul _
    rw [hsin2, mul_one] at hmul
    exact hmul
  have hb' : b = Real.sin θ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with heq | heq
    · exact heq
    · linarith
  refine ⟨?_, hb'⟩
  rw [hb'] at hr
  apply mul_right_cancel₀ (ne_of_gt hsin)
  rw [hr]
  ring

end QatlibQuantumEntanglement.Papers.QecSelfHard24
