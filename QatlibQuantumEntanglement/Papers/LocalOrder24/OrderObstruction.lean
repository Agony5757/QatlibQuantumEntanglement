module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Obstruction to witnesses with local partial ordering

arXiv:2409.17689v1, Definition 1, Proposition 1 and Eq. (12).
Testing density expectations is equivalent to Loewner order for
Hermitian operators. Tensoring the ordered positive factors preserves
that order. The qubit pair printed in Eq. (12) fails on a product state.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LocalOrder24

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder MatrixOrder Kronecker

variable {I A B : Type*}

/-- Definition 1 expressed by the trace of the difference on every
positive trace-one matrix. -/
def DensityOrdered [Fintype I] (C D : Matrix I I ℂ) : Prop :=
  ∀ ρ : Matrix I I ℂ, ρ.PosSemidef → ρ.trace = 1 → 0 ≤ ((D - C) * ρ).trace

/-- The local density-expectation order in Definition 1 is exactly the
ordinary Loewner order on Hermitian matrices. -/
theorem densityOrdered_iff_le [Fintype I] {C D : Matrix I I ℂ}
    (hC : C.IsHermitian) (hD : D.IsHermitian) :
    DensityOrdered C D ↔ C ≤ D := by
  constructor
  · intro h
    apply Matrix.le_iff.mpr
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD.sub hC, ?_⟩
    intro v
    by_cases hz : v = 0
    · simp [hz]
    let P := Matrix.vecMulVec v (star v)
    have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
    have hPn : P ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      intro hzero
      have hentry := congrFun (congrFun hzero i) i
      change v i * star (v i) = 0 at hentry
      exact (mul_ne_zero hi (by simpa using hi)) hentry
    have ht : P.trace ≠ 0 := fun hzero => hPn (hP.trace_eq_zero_iff.mp hzero)
    have hρ := h (P.trace⁻¹ • P) (hP.smul (inv_nonneg.mpr hP.trace_nonneg)) (by
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht])
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hρ
    have hPt := mul_nonneg hP.trace_nonneg hρ
    rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm] at hPt
    exact hPt
  · intro h ρ hρ _
    exact trace_mul_posSemidef_nonneg (Matrix.le_iff.mp h) hρ

/-- The unshifted witness construction in Eq. (3) is positive in the
bipartite case whenever both local order premises hold. -/
theorem ordered_product_difference_posSemidef [Fintype A] [Fintype B]
    {C D : Matrix A A ℂ} {E F : Matrix B B ℂ}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hE : E.PosSemidef) (hF : F.PosSemidef)
    (hA : DensityOrdered C D) (hB : DensityOrdered E F) :
    (D ⊗ₖ F - C ⊗ₖ E).PosSemidef := by
  have ha := Matrix.le_iff.mp ((densityOrdered_iff_le hC.isHermitian hD.isHermitian).mp hA)
  have hb := Matrix.le_iff.mp ((densityOrdered_iff_le hE.isHermitian hF.isHermitian).mp hB)
  have h : D ⊗ₖ F - C ⊗ₖ E = (D - C) ⊗ₖ F + C ⊗ₖ (F - E) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [h]
  exact (ha.kronecker hF).add (hC.kronecker hb)

/-- A bipartite difference constructed from density-ordered local
factors cannot have negative expectation on a density matrix. -/
theorem ordered_product_difference_nonneg [Fintype A] [Fintype B]
    {C D : Matrix A A ℂ} {E F : Matrix B B ℂ} {ρ : Matrix (A × B) (A × B) ℂ}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (hE : E.PosSemidef) (hF : F.PosSemidef)
    (hA : DensityOrdered C D) (hB : DensityOrdered E F) (hρ : ρ.PosSemidef) :
    0 ≤ ((D ⊗ₖ F - C ⊗ₖ E) * ρ).trace :=
  trace_mul_posSemidef_nonneg (ordered_product_difference_posSemidef hC hD hE hF hA hB) hρ

/-- The local observable `a I + b (X + Z)` in the computational basis. -/
def xzObservable (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then if i = 0 then a + b else a - b else b

/-- The difference of product observables printed in Eq. (12). -/
noncomputable def printedBellWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  xzObservable (8387 / 8192) (41 / 64) ⊗ₖ xzObservable (8387 / 8192) (41 / 64) -
    xzObservable 1 (85 / 128) ⊗ₖ xzObservable 1 (85 / 128)

/-- The local pure state with amplitudes proportional to `(2, 1)`. -/
noncomputable def productProbeLocal : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (if i = 0 then 2 else 1) * (if j = 0 then 2 else 1) / 5

private theorem probeLocal_pos : productProbeLocal.PosSemidef := by
  let v : Fin 2 → ℂ := fun i => if i = 0 then 2 else 1
  have h : productProbeLocal = (5⁻¹ : ℂ) • Matrix.vecMulVec v (star v) := by
    ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      norm_num [productProbeLocal, v, Matrix.vecMulVec_apply, hi, hj, div_eq_mul_inv, mul_comm, map_ofNat]
  rw [h]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num [Complex.le_def])

/-- Eq. (12) is negative on an explicit normalized separable state.
It therefore fails the defining nonnegativity property of a witness. -/
theorem printedBellWitness_product_counterexample :
    let ρ := productProbeLocal ⊗ₖ productProbeLocal
    IsSeparable ρ ∧ ρ.trace = 1 ∧
      (printedBellWitness * ρ).trace.re = -58195359 / 1677721600 := by
  refine ⟨IsSeparable.kronecker probeLocal_pos probeLocal_pos, ?_, ?_⟩
  · rw [Matrix.trace_kronecker]
    norm_num [productProbeLocal, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · norm_num [printedBellWitness, productProbeLocal, xzObservable, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
      Complex.mul_re, Complex.sub_re, Complex.div_re]

end QatlibQuantumEntanglement.Papers.LocalOrder24
