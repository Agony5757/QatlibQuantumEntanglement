module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement

/-!
# Conditioning the effective product effects

Equation (5) of [SenEtAl2021] normalizes a weighted sum of local
effective effects by its trace. Its separability follows from the
positive local factors, including when some individual outcomes vanish.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped Kronecker ComplexOrder

variable {ι κ I : Type*} [Fintype I]

/-- The unnormalized effective operator for the joint output in Eq. (5). -/
noncomputable def effective (p : I → ℝ) (A : I → Matrix ι ι ℂ)
    (B : I → Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ i, (p i : ℂ) • (A i ⊗ₖ B i)

/-- Positive local outcome operators give a separable effective operator. -/
theorem effective_separable
    (p : I → ℝ) (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) :
    IsSeparable (effective p A B) := by
  exact QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement.effective_separable p A B hp hA hB

/-- When the probability of the reference outcome vanishes, the unnormalized
effective operator is zero. -/
theorem effective_eq_zero_of_trace_eq_zero [Fintype ι] [Fintype κ]
    (p : I → ℝ) (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (htrace : (effective p A B).trace = 0) :
    effective p A B = 0 :=
  (effective_separable p A B hp hA hB).posSemidef.trace_eq_zero_iff.mp htrace

/-- For positive reference trace, the normalized operator in Eq. (5) is
separable and has trace one. -/
theorem conditioned_separable [Fintype ι] [Fintype κ]
    (p : I → ℝ) (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hp : ∀ i, 0 ≤ p i) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (k : ℝ) (hk : 0 < k) (htrace : (effective p A B).trace = (k : ℂ)) :
    IsSeparable ((k : ℂ)⁻¹ • effective p A B) ∧
      (((k : ℂ)⁻¹ • effective p A B).trace = 1) := by
  constructor
  · have hrescale :
        (k : ℂ)⁻¹ • effective p A B = effective (fun i => k⁻¹ * p i) A B := by
      simp only [effective, Finset.smul_sum, smul_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [hrescale]
    exact effective_separable _ A B (fun i => mul_nonneg (inv_nonneg.mpr hk.le) (hp i)) hA hB
  · rw [Matrix.trace_smul, htrace, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast hk.ne'

end QatlibQuantumEntanglement.Papers.MdiNonlin21
