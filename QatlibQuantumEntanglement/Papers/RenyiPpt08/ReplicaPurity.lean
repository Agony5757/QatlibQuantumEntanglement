module

public import QatlibQuantumEntanglement.Papers.WitSurvey14.FlipWitness
public import Mathlib.Analysis.Matrix.Order

/-!
# Replica purity of a finite quantum operation

Dierckx, Fannes and Vandenplas, arXiv:0803.0479v2, Eq. (1) and the
two-copy pullback of the output flip in the derivation of Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RenyiPpt08

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.WitSurvey14
open scoped Kronecker ComplexOrder

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

/-- A finite Kraus sum, with input and output spaces allowed to differ. -/
def krausOutput (V : K → Matrix J I ℂ) (X : Matrix I I ℂ) : Matrix J J ℂ :=
  ∑ a, V a * X * (V a)ᴴ

/-- The pullback of the output exchange operator under two copies of the map. -/
def replicaOperator (V : K → Matrix J I ℂ) : Matrix (I × I) (I × I) ℂ :=
  ∑ a, ∑ b, ((V a)ᴴ ⊗ₖ (V b)ᴴ) * flip (I := J) * (V a ⊗ₖ V b)

/-- The two-copy expectation recovers the bilinear purity pairing.
Identical inputs specialize to the source's Eq. (1). -/
theorem trace_replica_eq_output_pairing (V : K → Matrix J I ℂ) (X Y : Matrix I I ℂ) :
    ((X ⊗ₖ Y) * replicaOperator V).trace =
      (krausOutput V X * krausOutput V Y).trace := by
  classical
  rw [replicaOperator, krausOutput, krausOutput]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let L := (V a)ᴴ ⊗ₖ (V b)ᴴ
  let R := V a ⊗ₖ V b
  change ((X ⊗ₖ Y) * (L * flip (I := J) * R)).trace =
    (V a * X * (V a)ᴴ * (V b * Y * (V b)ᴴ)).trace
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have htensor : (R * (X ⊗ₖ Y)) * L = (V a * X * (V a)ᴴ) ⊗ₖ (V b * Y * (V b)ᴴ) := by
    simp only [R, L, Matrix.mul_kronecker_mul]
  rw [htensor, Matrix.trace_mul_comm, flip_trace_kronecker]

/-- Equation (1) for the output of the given finite operation. -/
theorem trace_replica_eq_output_purity [DecidableEq I] (V : K → Matrix J I ℂ) (X : Matrix I I ℂ) :
    ((X ⊗ₖ X) * replicaOperator V).trace = (krausOutput V X ^ 2).trace := by
  rw [pow_two, trace_replica_eq_output_pairing]

/-- Independent product outputs have multiplicative trace purity,
the product-input direction of the finite Rényi-2 comparison. -/
theorem trace_purity_kronecker [DecidableEq I] (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    ((A ⊗ₖ B) ^ 2).trace = (A ^ 2).trace * (B ^ 2).trace := by
  rw [pow_two, pow_two, pow_two, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The middle-factor swap of the two-copy product input in Eq. (6). -/
def regroupedCopy (ψ : I × J → ℂ) : (I × I) × (J × J) → ℂ :=
  fun ij => ψ (ij.1.1, ij.2.1) * ψ (ij.1.2, ij.2.2)

/-- The finite two-copy functional from Eq. (6). -/
def replicaFunctional (H : Matrix (I × I) (I × I) ℂ) (ψ : I × J → ℂ)
    (X : Matrix (J × J) (J × J) ℂ) : ℂ :=
  star (regroupedCopy ψ) ⬝ᵥ ((H ⊗ₖ X) *ᵥ regroupedCopy ψ)

omit [DecidableEq J] in
/-- Positivity of the two-copy functional in Eq. (6), once the first
channel's interaction is positive. -/
theorem replicaFunctional_nonneg {H : Matrix (I × I) (I × I) ℂ} (hH : H.PosSemidef)
    (ψ : I × J → ℂ) {X : Matrix (J × J) (J × J) ℂ} (hX : X.PosSemidef) :
    0 ≤ replicaFunctional H ψ X :=
  (hH.kronecker hX).dotProduct_mulVec_nonneg _

/-- With nonzero denominator, Eq. (7) gives a normalized positive functional. -/
theorem replicaFunctional_normalized {H : Matrix (I × I) (I × I) ℂ} (hH : H.PosSemidef)
    (ψ : I × J → ℂ) (hne : replicaFunctional H ψ 1 ≠ 0) :
    replicaFunctional H ψ 1 / replicaFunctional H ψ 1 = 1 ∧
      ∀ X : Matrix (J × J) (J × J) ℂ, X.PosSemidef →
        0 ≤ (replicaFunctional H ψ X / replicaFunctional H ψ 1).re := by
  constructor
  · exact div_self hne
  · intro X hX
    have hnum := replicaFunctional_nonneg hH ψ hX
    have hden := replicaFunctional_nonneg hH ψ (Matrix.PosSemidef.one (n := J × J))
    have real_of_nonneg (z : ℂ) (hz : 0 ≤ z) : z = (z.re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
    conv_rhs =>
      rw [real_of_nonneg _ hnum, real_of_nonneg _ hden, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg (Complex.nonneg_iff.mp hnum).1 (Complex.nonneg_iff.mp hden).1

end QatlibQuantumEntanglement.Papers.RenyiPpt08
