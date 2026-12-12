module

public import QatlibQuantumEntanglement.Papers.WitSurvey14.FlipWitness
public import QatlibQuantumEntanglement.Papers.SymWit09.Realignment
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing

/-!
# Local filtering and the weak realignment test

Hertz, Arnhem, Asadian and Cerf, arXiv:2104.07510v2, Eqs. (2), (3),
and (20)–(25), in finite preferred-basis coordinates.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvFilter21

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.WitSurvey14
open QatlibQuantumEntanglement.Papers.SymWit09 (realign)
open scoped Kronecker ComplexOrder

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

/-- The unnormalized successful branch of a product filter. -/
def filter (L : Matrix A I ℂ) (R : Matrix B J ℂ) (ρ : Matrix (I × J) (I × J) ℂ) :
    Matrix (A × B) (A × B) ℂ := (L ⊗ₖ R) * ρ * (L ⊗ₖ R)ᴴ

omit [Fintype A] [Fintype B] in
/-- A local filter transforms each of the two local factors independently. -/
theorem filter_kronecker (L : Matrix A I ℂ) (R : Matrix B J ℂ)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    filter L R (X ⊗ₖ Y) = (L * X * Lᴴ) ⊗ₖ (R * Y * Rᴴ) := by
  simp only [filter, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- A successful product filter preserves the finite positive-product cone. -/
theorem filter_positive_product_sum {S : Type*} [Fintype S]
    (L : Matrix A I ℂ) (R : Matrix B J ℂ) (X : S → Matrix I I ℂ)
    (Y : S → Matrix J J ℂ) (hX : ∀ i, (X i).PosSemidef) (hY : ∀ i, (Y i).PosSemidef) :
    filter L R (∑ i, X i ⊗ₖ Y i) =
      ∑ i, (L * X i * Lᴴ) ⊗ₖ (R * Y i * Rᴴ) ∧
    (∀ i, (L * X i * Lᴴ).PosSemidef ∧ (R * Y i * Rᴴ).PosSemidef) := by
  constructor
  · simp only [filter, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]
  · intro i
    exact ⟨(hX i).mul_mul_conjTranspose_same L, (hY i).mul_mul_conjTranspose_same R⟩

/-- If the success trace is nonzero, trace division gives a normalized branch. -/
theorem filter_normalized_trace (L : Matrix A I ℂ) (R : Matrix B J ℂ)
    (ρ : Matrix (I × J) (I × J) ℂ) (ht : (filter L R ρ).trace ≠ 0) :
    (((filter L R ρ).trace)⁻¹ • filter L R ρ).trace = 1 := by
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]

/-- Equation (25) for basis realignment. -/
theorem trace_realign_kronecker (X Y : Matrix I I ℂ) :
    (realign (X ⊗ₖ Y)).trace = (X * Yᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, realign, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- The weak realignment trace is the flip expectation of the partial transpose. -/
theorem trace_realign_eq_trace_flip_partialTranspose [DecidableEq I]
    (ρ : Matrix (I × I) (I × I) ℂ) :
    (realign ρ).trace = (flip (I := I) * partialTransposeRef ρ).trace := by
  change (realign ρ).trace = ∑ i : I × I, (QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := I) *ᵥ fun j => partialTransposeRef ρ j i) i
  simp only [flip_mulVec, Matrix.trace, Matrix.diag_apply, realign, Matrix.of_apply,
    partialTransposeRef_apply]
  rfl

/-- The weak realignment value is at most one on every trace-one PPT input. -/
theorem trace_realign_re_le_one_of_ppt [DecidableEq I]
    (ρ : Matrix (I × I) (I × I) ℂ) (ht : ρ.trace = 1)
    (hppt : (partialTransposeRef ρ).PosSemidef) : (realign ρ).trace.re ≤ 1 := by
  have h := trace_mul_posSemidef_nonneg (one_sub_flip_posSemidef (I := I)) hppt
  have htrace : (partialTransposeRef ρ).trace = ρ.trace := rfl
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrace, ht,
    ← trace_realign_eq_trace_flip_partialTranspose] at h
  have hreal := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re, Complex.one_re, sub_nonneg] at hreal
  exact hreal

end QatlibQuantumEntanglement.Papers.CvFilter21
