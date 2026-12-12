module

public import QatlibQuantumEntanglement.Papers.SpaOptimal13.Optimality
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Full spanning and positive operators in the exposed face

Kye, arXiv:1501.00768v1, Eq. (3) and Proposition 2.2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullSpanWit15

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers.SpaOptimal13
open scoped ComplexOrder

variable {I : Type*} [Fintype I]

private theorem pureState_mulVec (u x : I → ℂ) :
    pureState u *ᵥ x = (star u ⬝ᵥ x) • u := by
  simpa only [pureState, op_smul_eq_smul] using Matrix.vecMulVec_mulVec u (star u) x

omit [Fintype I] in
private theorem pureState_ne_zero {u : I → ℂ} (hu : u ≠ 0) : pureState u ≠ 0 := by
  intro hp
  apply hu
  ext i
  have hi := congrArg (fun M : Matrix I I ℂ => M i i) hp
  change u i * star (u i) = 0 at hi
  simpa using hi

/-- The annihilator form of Proposition 2.2. A set of tested vectors spans
exactly when its expectation constraints force every positive operator to vanish. -/
theorem span_eq_top_iff_positive_face_trivial (Z : Set (I → ℂ)) :
    Submodule.span ℂ Z = ⊤ ↔
      ∀ P : Matrix I I ℂ, P.PosSemidef → (∀ z ∈ Z, star z ⬝ᵥ (P *ᵥ z) = 0) → P = 0 := by
  classical
  constructor
  · intro hs P hP hz
    have hker : Submodule.span ℂ Z ≤ P.mulVecLin.ker := by
      rw [Submodule.span_le]
      intro z hmem
      exact hP.dotProduct_mulVec_zero_iff.mp (hz z hmem)
    rw [hs, top_le_iff] at hker
    apply Matrix.toLin'.injective
    rw [map_zero, Matrix.toLin'_apply', LinearMap.ker_eq_top.mp hker]
  · intro h
    by_contra hs
    obtain ⟨f, hf, hker⟩ := (Submodule.span ℂ Z).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
    let u : I → ℂ := fun i => star (f (Pi.single i 1))
    have hpair (z : I → ℂ) : star u ⬝ᵥ z = f z := by
      have hsum : (∑ i, z i • Pi.single i (1 : ℂ)) = z := by
        ext j
        simp [Pi.single_apply, mul_ite]
      calc
        star u ⬝ᵥ z = ∑ i, z i * f (Pi.single i 1) := by
          simp only [dotProduct, Pi.star_apply, u, star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = f (∑ i, z i • Pi.single i 1) := by
          simp_rw [map_sum, map_smul, smul_eq_mul]
        _ = f z := congrArg f hsum
    have hu : u ≠ 0 := by
      intro hu0
      apply hf
      apply LinearMap.ext
      intro z
      rw [← hpair z, hu0, star_zero, zero_dotProduct, LinearMap.zero_apply]
    apply pureState_ne_zero hu
    refine h (pureState u) (Matrix.posSemidef_vecMulVec_self_star _) fun z hz => ?_
    have hzker : f z = 0 := hker (Submodule.subset_span hz)
    rw [pureState_mulVec, hpair, hzker, zero_smul, dotProduct_zero]

/-- Proposition 2.2 applied to the witness zero-product set of Eq. (3). -/
theorem zeroProducts_span_iff_positive_face_trivial
    {A B : Type*} [Fintype A] [Fintype B] (W : Matrix (A × B) (A × B) ℂ) :
    Submodule.span ℂ (zeroProductVectors W) = ⊤ ↔
      ∀ P : Matrix (A × B) (A × B) ℂ, P.PosSemidef →
        (∀ z ∈ zeroProductVectors W, star z ⬝ᵥ (P *ᵥ z) = 0) → P = 0 :=
  span_eq_top_iff_positive_face_trivial _

end QatlibQuantumEntanglement.Papers.FullSpanWit15
