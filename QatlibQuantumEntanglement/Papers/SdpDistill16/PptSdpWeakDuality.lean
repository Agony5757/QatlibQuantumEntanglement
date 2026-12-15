module

public import Mathlib.Basic.Real.Basic
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak duality of the PPT SDP upper bound on distillable entanglement

ArXiv:1601.07940v4, Eqs. (7)–(8) (primal and dual SDPs for `W(ρ)`), Slater feasibility
`U = 3 • 1`, `V = 1`, and Proposition 5 strict separation `3/2 < 5/3` between `W(ρ(1/2))` and the
partial-transpose trace norm `‖ρ(1/2)^{TB}‖₁`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SdpDistill16

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- Weak duality between the primal SDP (7) and dual SDP (8) for `W(ρ)`: every primal feasible
operator `R` (`-1 ≤ R ≤ 1`, `R^{TB} ≥ 0`) and dual feasible pair `(U, V)` (`U, V ≥ 0`,
`(U - V)^{TB} ≥ ρ`) satisfy `Tr(ρ^{TB} R) ≤ Tr(U + V)`. -/
theorem sdp_weak_duality {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ R U V : Matrix (A × B) (A × B) ℂ)
    (hR1 : (1 - R).PosSemidef) (hR2 : (1 + R).PosSemidef)
    (hR_ppt : (partialTransposeRef R).PosSemidef)
    (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hdual : (partialTransposeRef (U - V) - ρ).PosSemidef) :
    (partialTransposeRef ρ * R).trace ≤ (U + V).trace := by
  have h1 : 0 ≤ (U * (1 - R)).trace := trace_mul_posSemidef_nonneg hU hR1
  have h2 : 0 ≤ (V * (1 + R)).trace := trace_mul_posSemidef_nonneg hV hR2
  have h3 : 0 ≤ ((partialTransposeRef (U - V) - ρ) * partialTransposeRef R).trace :=
    trace_mul_posSemidef_nonneg hdual hR_ppt
  have hpt :
      ((partialTransposeRef (U - V) - ρ) * partialTransposeRef R).trace =
        ((U - V) * R).trace - (partialTransposeRef ρ * R).trace := by
    rw [sub_mul, Matrix.trace_sub,
      ← trace_mul_partialTranspose (partialTransposeRef (U - V)) (partialTransposeRef R),
      partialTransposeRef_involutive, partialTransposeRef_involutive,
      ← trace_mul_partialTranspose ρ (partialTransposeRef R),
      partialTransposeRef_involutive]
  have halg :
      (U + V).trace - (partialTransposeRef ρ * R).trace =
        (U * (1 - R)).trace + (V * (1 + R)).trace +
          ((partialTransposeRef (U - V) - ρ) * partialTransposeRef R).trace := by
    rw [hpt, mul_sub, mul_one, mul_add, mul_one, sub_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub]
    ring
  rw [← sub_nonneg, halg]
  exact add_nonneg (add_nonneg h1 h2) h3

/-- Partial transpose preserves the identity matrix. -/
theorem partialTransposeRef_one {A B : Type*} [DecidableEq A] [DecidableEq B] :
    partialTransposeRef (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [partialTransposeRef_apply, Matrix.one_apply, Prod.mk.injEq, eq_comm]

/-- Partial transpose commutes with scalar multiplication and subtraction. -/
theorem partialTransposeRef_smul_sub {A B : Type*} (c : ℂ) (X Y : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRef (c • X - Y) = c • partialTransposeRef X - partialTransposeRef Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [partialTransposeRef_apply]

/-- Slater point of Eq. (8): choosing `U = 3 • 1` and `V = 1` gives `(U - V)^{TB} = 2 • 1`. -/
theorem slater_dual_difference {A B : Type*} [DecidableEq A] [DecidableEq B] :
    partialTransposeRef ((3 : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - 1) = (2 : ℂ) • 1 := by
  rw [partialTransposeRef_smul_sub, partialTransposeRef_one]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.one_apply]
  split_ifs <;> norm_num

/-- Proposition 5 (Eq. (11)): for `α = 1/2`, the partial-transpose trace norm formula
`1 + (4/3) √(α(1 - α))` equals `5/3`, strictly larger than the optimal `W(ρ(1/2)) = 3/2`. -/
theorem prop5_strict_separation :
    (1 : ℝ) + (4 / 3 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 5 / 3 ∧
      (3 / 2 : ℝ) < 5 / 3 := by
  constructor
  · have h : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h]
    norm_num
  · norm_num

end QatlibQuantumEntanglement.Papers.SdpDistill16
