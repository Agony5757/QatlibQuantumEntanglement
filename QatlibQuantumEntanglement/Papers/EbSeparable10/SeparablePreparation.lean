module

public import QatlibQuantumEntanglement.Papers.PPTCompose26.Composition.SpecialFamilies
public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import QuantumInfo.ForMathlib.Matrix

/-!
# Separable preparation from maximally entangled input

Wang, Li and Long, arXiv:1004.3496v3, Theorem 1 and Eqs. (8)–(13).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EbSeparable10

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped Kronecker MatrixOrder ComplexOrder

private theorem omega_block (d : ℕ) (i j : Fin d) :
    block (pureState (omegaVec d)) i j = Matrix.single i j 1 := by
  ext a b
  by_cases h₁ : i = a <;> by_cases h₂ : j = b <;>
    simp [pureState, Matrix.vecMulVec_apply, omegaVec, h₁, h₂]

/-- The unnormalized maximally entangled input yields the transpose of
each measurement effect tensored with its prepared output. -/
theorem measurePrepare_maxEntInput {d k : ℕ} (K σ : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    refMap (Fin d) (measurePrepareMap K σ) (pureState (omegaVec d)) =
      ∑ a, ((K a)ᴴ * K a)ᵀ ⊗ₖ σ a := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [refMap_apply, omega_block, measurePrepareMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

/-- Tracing the branch output gives a trace pairing against the
measurement effects weighted by the prepared traces. -/
theorem measurePrepare_trace_pairing {d k : ℕ} (K σ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (measurePrepareMap K σ X).trace =
      ((∑ a, (σ a).trace • ((K a)ᴴ * K a)) * X).trace := by
  simp only [measurePrepareMap_apply, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.smul_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.trace_mul_cycle, mul_comm]

/-- Unit trace of the target product sum makes the constructed
completely positive branch trace nonincreasing on positive inputs. -/
theorem measurePrepare_trace_nonincreasing_of_target_trace {d k : ℕ}
    (K A σ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ a, (K a)ᴴ * K a = (A a)ᵀ) (hσ : ∀ a, (σ a).PosSemidef)
    (htrace : (∑ a, A a ⊗ₖ σ a).trace = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) :
    (measurePrepareMap K σ X).trace.re ≤ X.trace.re := by
  let Q := ∑ a, (σ a).trace • ((K a)ᴴ * K a)
  have hQpos : Q.PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ =>
      (Matrix.posSemidef_conjTranspose_mul_self (K a)).smul (hσ a).trace_nonneg
  have hQtr : Q.trace = 1 := by
    unfold Q
    simp only [Matrix.trace_sum, Matrix.trace_smul, hK, Matrix.trace_transpose, smul_eq_mul]
    simp only [Matrix.trace_sum, Matrix.trace_kronecker] at htrace
    simpa only [mul_comm] using htrace
  have hQtraceReal : Q.trace.re = 1 := by simp [hQtr]
  have heigsum := hQpos.isHermitian.trace_eq_sum_eigenvalues
  have heigle (a : Fin d) : hQpos.isHermitian.eigenvalues a ≤ 1 := by
    rw [← hQtraceReal, heigsum, Complex.re_sum]
    exact Finset.single_le_sum (fun i _ => hQpos.eigenvalues_nonneg i) (Finset.mem_univ a)
  have hQle : Q ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa using (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff hQpos.isHermitian 1).mp heigle
  have hp := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg (Matrix.le_iff.mp hQle) hX)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hp
  rw [measurePrepare_trace_pairing]
  exact sub_nonneg.mp hp

/-- Every finite positive product decomposition in equal local
dimensions is obtained by a measure-and-prepare branch. The normalized
input yields the target multiplied by the reciprocal local dimension. -/
theorem positiveProducts_from_maxEntInput {d k : ℕ} (A σ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (hσ : ∀ i, (σ i).PosSemidef) :
    ∃ K : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ a, (K a)ᴴ * K a = (A a)ᵀ) ∧ IsEntanglementBreaking (measurePrepareMap K σ) ∧
      refMap (Fin d) (measurePrepareMap K σ) maximallyEntangledProjector =
        ((d : ℂ)⁻¹) • ∑ a, A a ⊗ₖ σ a := by
  have hg (a : Fin k) : ∃ C : Matrix (Fin d) (Fin d) ℂ, (A a)ᵀ = Cᴴ * C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((hA a).transpose.nonneg)
  choose K hK using hg
  refine ⟨K, fun a => (hK a).symm, isEntanglementBreaking_measurePrepareMap K σ hσ, ?_⟩
  change refMap (Fin d) (measurePrepareMap K σ)
    (((Fintype.card (Fin d) : ℂ)⁻¹) • pureState (omegaVec d)) = _
  rw [Fintype.card_fin, map_smul, measurePrepare_maxEntInput]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [← hK, Matrix.transpose_transpose]

/-- When the selected target has trace one, the branch from the normalized
maximally entangled state has success weight 1/d. -/
theorem positiveProducts_successTrace {d k : ℕ} (A σ : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (hσ : ∀ i, (σ i).PosSemidef)
    (htrace : (∑ a, A a ⊗ₖ σ a).trace = 1) :
    ∃ K : Fin k → Matrix (Fin d) (Fin d) ℂ,
      IsEntanglementBreaking (measurePrepareMap K σ) ∧
      (refMap (Fin d) (measurePrepareMap K σ) maximallyEntangledProjector).trace = (d : ℂ)⁻¹ ∧
      ∀ X : Matrix (Fin d) (Fin d) ℂ, X.PosSemidef →
        (measurePrepareMap K σ X).trace.re ≤ X.trace.re := by
  obtain ⟨K, hGram, hK, h⟩ := positiveProducts_from_maxEntInput A σ hA hσ
  exact ⟨K, hK, by rw [h, Matrix.trace_smul, htrace, smul_eq_mul, mul_one],
    measurePrepare_trace_nonincreasing_of_target_trace K A σ hGram hσ htrace⟩

end QatlibQuantumEntanglement.Papers.EbSeparable10
