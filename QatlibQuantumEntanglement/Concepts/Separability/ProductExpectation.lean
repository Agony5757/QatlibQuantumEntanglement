module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp

/-!
# Product expectations on the local unit spheres
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped Kronecker InnerProductSpace

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The real expectation of a bipartite operator on a product ket. -/
def productExpectation (W : Matrix (A × B) (A × B) ℂ)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) : ℝ :=
  let z := prodVec (WithLp.ofLp a) (WithLp.ofLp b)
  (star z ⬝ᵥ (W *ᵥ z)).re

/-- The product-ket expectation is its trace pairing with the corresponding projector. -/
theorem productExpectation_trace (W : Matrix (A × B) (A × B) ℂ)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) :
    productExpectation W a b =
      (W * pureState (prodVec (WithLp.ofLp a) (WithLp.ofLp b))).trace.re := by
  rw [productExpectation, pureState, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem unitProjector_trace {I : Type*} [Fintype I]
    (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1) :
    (pureState (WithLp.ofLp x)).trace = 1 := by
  rw [pureState, Matrix.trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_one_of_norm_eq_one hx

/-- The trace of the projector of a unit product ket is one. -/
theorem productProjector_trace (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (pureState (prodVec (WithLp.ofLp a) (WithLp.ofLp b))).trace = 1 := by
  rw [pureState_prodVec, Matrix.trace_kronecker, unitProjector_trace a ha,
    unitProjector_trace b hb, mul_one]

/-- An identity shift subtracts the same scalar from each unit product expectation. -/
theorem productExpectation_sub_identity [DecidableEq A] [DecidableEq B]
    (W : Matrix (A × B) (A × B) ℂ) (c : ℝ)
    (a : EuclideanSpace ℂ A) (b : EuclideanSpace ℂ B) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    productExpectation (W - (c : ℂ) • 1) a b = productExpectation W a b - c := by
  rw [productExpectation_trace, productExpectation_trace, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, productProjector_trace a b ha hb,
    smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]

/-- On nonempty local spaces the minimum over normalized product kets is attained. -/
theorem exists_productExpectation_min [Nonempty A] [Nonempty B]
    (W : Matrix (A × B) (A × B) ℂ) :
    ∃ a : EuclideanSpace ℂ A, ∃ b : EuclideanSpace ℂ B,
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ∀ x : EuclideanSpace ℂ A, ∀ y : EuclideanSpace ℂ B,
        ‖x‖ = 1 → ‖y‖ = 1 → productExpectation W a b ≤ productExpectation W x y := by
  classical
  let S := (Metric.sphere (0 : EuclideanSpace ℂ A) 1) ×ˢ
    (Metric.sphere (0 : EuclideanSpace ℂ B) 1)
  let f (p : EuclideanSpace ℂ A × EuclideanSpace ℂ B) := productExpectation W p.1 p.2
  have hcompact : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hnonempty : S.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    refine ⟨(EuclideanSpace.basisFun A ℂ a, EuclideanSpace.basisFun B ℂ b), ?_, ?_⟩
    · simpa only [Metric.mem_sphere, dist_zero_right] using (EuclideanSpace.basisFun A ℂ).norm_eq_one a
    · simpa only [Metric.mem_sphere, dist_zero_right] using (EuclideanSpace.basisFun B ℂ).norm_eq_one b
  have hcontinuous : Continuous f := by
    unfold f productExpectation prodVec Matrix.mulVec dotProduct
    simp only [Pi.star_apply]
    fun_prop (disch := exact PiLp.continuous_apply _ _ _)
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty hcontinuous.continuousOn
  refine ⟨p.1, p.2, ?_, ?_, ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using hp.1
  · simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
  · intro x y hx hy
    have hxy : (x, y) ∈ S :=
      ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hx,
        by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩
    exact hmin hxy

end QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation
