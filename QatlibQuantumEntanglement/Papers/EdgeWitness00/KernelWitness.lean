module

public import QatlibQuantumEntanglement.Concepts.Separability.Decomposable
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.PPTSubtraction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The identity-shift witness for an edge state

Lewenstein, Kraus, Horodecki and Cirac, arXiv:quant-ph/0005112v1,
Lemma 1 and Eqs. (3)–(5) with the identity as the subtracted
positive operator. The strict lower bound follows from compactness
and the absence of a simultaneous product kernel vector.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EdgeWitness00

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder InnerProductSpace

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The projector determined by two local coordinate vectors. -/
def localProductProjector (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    Matrix (A × B) (A × B) ℂ :=
  pureState (prodVec (WithLp.ofLp a) (WithLp.ofLp b))

private theorem trace_mul_pure {I : Type*} [Fintype I] (X : Matrix I I ℂ) (v : I → ℂ) :
    (X * pureState v).trace = star v ⬝ᵥ (X *ᵥ v) := by
  rw [pureState, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem productProjector_trace_of_unit
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (localProductProjector a b).trace = 1 := by
  have ha' : star (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp a = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_self_eq_one_of_norm_eq_one ha
  have hb' : star (WithLp.ofLp b) ⬝ᵥ WithLp.ofLp b = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact inner_self_eq_one_of_norm_eq_one hb
  rw [localProductProjector, ← one_mul (pureState _), trace_mul_pure, one_mulVec]
  have hprod : star (prodVec (WithLp.ofLp a) (WithLp.ofLp b)) ⬝ᵥ
      prodVec (WithLp.ofLp a) (WithLp.ofLp b) =
        (star (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp a) *
          (star (WithLp.ofLp b) ⬝ᵥ WithLp.ofLp b) := by
    simp only [dotProduct, Fintype.sum_prod_type, prodVec, Pi.star_apply,
      star_mul, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hprod, ha', hb', mul_one]

omit [DecidableEq A] [DecidableEq B] in
private theorem positive_product_trace (P Q : Matrix (A × B) (A × B) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B)
    (hne : let z := prodVec (WithLp.ofLp a) (WithLp.ofLp b)
           let zc := prodVec (star (WithLp.ofLp a)) (WithLp.ofLp b)
           P *ᵥ z ≠ 0 ∨ Q *ᵥ zc ≠ 0) :
    0 < ((P + partialTransposeRef Q) * localProductProjector a b).trace.re := by
  let z := prodVec (WithLp.ofLp a) (WithLp.ofLp b)
  let zc := prodVec (star (WithLp.ofLp a)) (WithLp.ofLp b)
  have hreal (R : Matrix (A × B) (A × B) ℂ) (hR : R.PosSemidef) (v : A × B → ℂ) :
      0 ≤ (star v ⬝ᵥ (R *ᵥ v)).re ∧
        (R *ᵥ v ≠ 0 → 0 < (star v ⬝ᵥ (R *ᵥ v)).re) := by
    have hn := hR.dotProduct_mulVec_nonneg v
    obtain ⟨hr, hi⟩ := Complex.le_def.mp hn
    simp only [Complex.zero_re] at hr
    refine ⟨hr, fun hne => lt_of_le_of_ne hr fun hz => hne ?_⟩
    exact hR.dotProduct_mulVec_zero_iff.mp (Complex.ext hz.symm hi.symm)
  have hs :
      ((P + partialTransposeRef Q) * localProductProjector a b).trace =
        star z ⬝ᵥ (P *ᵥ z) + star zc ⬝ᵥ (Q *ᵥ zc) := by
    rw [Matrix.add_mul, Matrix.trace_add, localProductProjector, trace_mul_pure,
      ← trace_mul_partialTranspose (partialTransposeRef Q), partialTransposeRef_involutive,
      partialTransposeRef_pureState_prodVec, trace_mul_pure]
  rw [hs, Complex.add_re]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg ((hreal P hP z).2 h) (hreal Q hQ zc).1
  · exact add_pos_of_nonneg_of_pos (hreal P hP z).1 ((hreal Q hQ zc).2 h)

/-- With C equal to the identity, Eq. (5) is nonnegative on unit product
vectors and negative on the PPT target. The kernel condition asserts that
no unit product vector and its partial conjugate are both annihilated. -/
theorem exists_identity_shift_witness
    {δ P Q : Matrix (A × B) (A × B) ℂ}
    (ht : δ.trace = 1)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPδ : P * δ = 0) (hQδ : Q * partialTransposeRef δ = 0)
    (hker : ∀ a : EuclideanSpace ℂ A, ∀ b : EuclideanSpace ℂ B,
      ‖a‖ = 1 → ‖b‖ = 1 →
        P *ᵥ prodVec (WithLp.ofLp a) (WithLp.ofLp b) ≠ 0 ∨
        Q *ᵥ prodVec (star (WithLp.ofLp a)) (WithLp.ofLp b) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      let W := P + partialTransposeRef Q - (ε : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)
      (∀ a : EuclideanSpace ℂ A, ∀ b : EuclideanSpace ℂ B, ‖a‖ = 1 → ‖b‖ = 1 →
        0 ≤ (W * localProductProjector a b).trace.re) ∧ (W * δ).trace.re < 0 := by
  let S := (Metric.sphere (0 : EuclideanSpace ℂ A) 1) ×ˢ
    (Metric.sphere (0 : EuclideanSpace ℂ B) 1)
  let D := P + partialTransposeRef Q
  let score (p : EuclideanSpace ℂ A × EuclideanSpace ℂ B) :=
    (D * localProductProjector p.1 p.2).trace.re
  have hcompact : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hcontinuous : Continuous score := by
    unfold score D localProductProjector pureState prodVec Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    fun_prop (disch := exact PiLp.continuous_apply _ _ _)
  have hpositive (p : EuclideanSpace ℂ A × EuclideanSpace ℂ B) (hp : p ∈ S) : 0 < score p := by
    have ha : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
    have hb : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
    exact positive_product_trace P Q hP hQ p.1 p.2 (hker p.1 p.2 ha hb)
  obtain ⟨ε, hε, hbound⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε ≤ score p := by
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hpmin⟩ := hcompact.exists_isMinOn hS hcontinuous.continuousOn
      exact ⟨score p, hpositive p hp, fun q hq => hpmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => (hS ⟨p, hp⟩).elim⟩
  refine ⟨ε, hε, ?_, ?_⟩
  · intro a b ha hb
    have hp : (a, b) ∈ S := ⟨by simpa [Metric.mem_sphere, dist_zero_right] using ha,
      by simpa [Metric.mem_sphere, dist_zero_right] using hb⟩
    have h := hbound (a, b) hp
    change ε ≤ ((P + partialTransposeRef Q) * localProductProjector a b).trace.re at h
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, productProjector_trace_of_unit a b ha hb, smul_eq_mul, mul_one,
      Complex.sub_re, Complex.ofReal_re]
    linarith
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, ht, smul_eq_mul, mul_one, Matrix.add_mul, Matrix.trace_add,
      hPδ, ← trace_mul_partialTranspose (partialTransposeRef Q), partialTransposeRef_involutive,
      hQδ]
    simpa using hε


/-- On a PPT target the witness in Lemma 1 cannot have a decomposable
positive-plus-partial-transpose representation. -/
theorem exists_nondecomposable_identity_shift_witness
    {δ P Q : Matrix (A × B) (A × B) ℂ}
    (hδ : δ.PosSemidef) (hΓ : (partialTransposeRef δ).PosSemidef) (ht : δ.trace = 1)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hPδ : P * δ = 0) (hQδ : Q * partialTransposeRef δ = 0)
    (hker : ∀ a : EuclideanSpace ℂ A, ∀ b : EuclideanSpace ℂ B,
      ‖a‖ = 1 → ‖b‖ = 1 →
        P *ᵥ prodVec (WithLp.ofLp a) (WithLp.ofLp b) ≠ 0 ∨
        Q *ᵥ prodVec (star (WithLp.ofLp a)) (WithLp.ofLp b) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      let W := P + partialTransposeRef Q - (ε : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)
      (∀ a : EuclideanSpace ℂ A, ∀ b : EuclideanSpace ℂ B, ‖a‖ = 1 → ‖b‖ = 1 →
        0 ≤ (W * localProductProjector a b).trace.re) ∧
      (W * δ).trace.re < 0 ∧
      ¬∃ P' Q' : Matrix (A × B) (A × B) ℂ, P'.PosSemidef ∧ Q'.PosSemidef ∧
        W = P' + partialTransposeRef Q' := by
  obtain ⟨ε, hε, hprod, hdet⟩ := exists_identity_shift_witness ht hP hQ hPδ hQδ hker
  refine ⟨ε, hε, hprod, hdet, ?_⟩
  rintro ⟨P', Q', hP', hQ', hW⟩
  have hpos := QatlibQuantumEntanglement.Concepts.Separability.Decomposable.trace_nonnegative_of_ppt
    hP' hQ' hδ hΓ
  rw [hW] at hdet
  exact (not_lt_of_ge (Complex.le_def.mp hpos).1) hdet

end QatlibQuantumEntanglement.Papers.EdgeWitness00
