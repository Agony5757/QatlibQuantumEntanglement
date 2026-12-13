module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A paired stabilizer Bell term

The two stabilizer replacement from arXiv:2002.01843v1, Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.StabBell20

open Matrix
open scoped Kronecker

/-- A deterministic outcome or product of outcomes is a sign. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The designated site uses A+B for the first term and A−B for the second. -/
def localScore (a b p q : Bool) : ℝ :=
  (sign a + sign b) * sign p + (sign a - sign b) * sign q

/-- Every deterministic assignment gives absolute value two for
the source's paired term. -/
theorem localScore_abs (a b p q : Bool) : |localScore a b p q| = 2 := by
  cases a <;> cases b <;> cases p <;> cases q <;> norm_num [localScore, sign]

variable {A R : Type*}

/-- Pairing at the designated site, with all other local factors
assembled into the two operators on the second tensor factor. -/
def pairOperator (X Y : Matrix A A ℂ) (P Q : Matrix R R ℂ) :
    Matrix (A × R) (A × R) ℂ :=
  (X + Y) ⊗ₖ P + (X - Y) ⊗ₖ Q

/-- The first bisecting measurement at the designated site. -/
noncomputable def plusMeasurement (X Z : Matrix A A ℂ) : Matrix A A ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (X + Z)

/-- The second bisecting measurement at the designated site. -/
noncomputable def minusMeasurement (X Z : Matrix A A ℂ) : Matrix A A ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (X - Z)

/-- The source's bipartite expression equals √2 times the sum of
the two stabilizer operators. -/
theorem pairOperator_rotated (X Z : Matrix A A ℂ) (P Q : Matrix R R ℂ) :
    pairOperator (plusMeasurement X Z) (minusMeasurement X Z) P Q =
      (Real.sqrt 2 : ℂ) • (X ⊗ₖ P + Z ⊗ₖ Q) := by
  let r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hr : r * 2 = (Real.sqrt 2 : ℂ) := by
    dsimp [r]
    push_cast
    ring
  have hsum : plusMeasurement X Z + minusMeasurement X Z = (Real.sqrt 2 : ℂ) • X := by
    change r • (X + Z) + r • (X - Z) = _
    rw [← smul_add, show (X + Z) + (X - Z) = X + X by abel]
    rw [← two_smul ℂ, smul_smul, hr]
  have hsub : plusMeasurement X Z - minusMeasurement X Z = (Real.sqrt 2 : ℂ) • Z := by
    change r • (X + Z) - r • (X - Z) = _
    rw [← smul_sub, show (X + Z) - (X - Z) = Z + Z by abel]
    rw [← two_smul ℂ, smul_smul, hr]
  rw [pairOperator, hsum, hsub, smul_kronecker, smul_kronecker, ← smul_add]

/-- A normalized expectation that is one on each stabilizer gives
the exact 2√2 value under the source measurements. -/
theorem pairOperator_saturation (X Z : Matrix A A ℂ) (P Q : Matrix R R ℂ)
    (φ : Matrix (A × R) (A × R) ℂ →ₗ[ℂ] ℂ)
    (hX : φ (X ⊗ₖ P) = 1) (hZ : φ (Z ⊗ₖ Q) = 1) :
    φ (pairOperator (plusMeasurement X Z) (minusMeasurement X Z) P Q) =
      2 * (Real.sqrt 2 : ℂ) := by
  rw [pairOperator_rotated, map_smul, map_add, hX, hZ, smul_eq_mul]
  ring

end QatlibQuantumEntanglement.Papers.StabBell20
