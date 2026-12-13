module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega

/-!
# Projected facet normals and the exposed-ray kernel

The matrix equality and rank argument of arXiv:2103.17247v1,
Eq. (11) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConeProj21

open Matrix

/-- The projected ray and the embedded normal have the same value as
the original ray and its constrained normal. -/
theorem projected_ray_pairing {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (T : Matrix I J ℝ) (z : J → ℝ) :
    (w ᵥ* T) ⬝ᵥ z = w ⬝ᵥ (T *ᵥ z) :=
  (Matrix.dotProduct_mulVec _ _ _).symm

/-- Nonpositivity and the equality conditions on the individual rays
are preserved by the actual coordinate embedding and its transpose. -/
theorem projected_ray_face {I J R : Type*} [Fintype I] [Fintype J]
    (w : R → I → ℝ) (T : Matrix I J ℝ) (z : J → ℝ)
    (h : ∀ i, w i ⬝ᵥ (T *ᵥ z) ≤ 0) :
    (∀ i, (w i ᵥ* T) ⬝ᵥ z ≤ 0) ∧
      {i | (w i ᵥ* T) ⬝ᵥ z = 0} = {i | w i ⬝ᵥ (T *ᵥ z) = 0} := by
  simp_rw [projected_ray_pairing]
  exact ⟨h, trivial⟩

variable {E F K : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup K] [Module ℝ K]

/-- If the original exposed rays have one-dimensional normal kernel,
restricting to the injectively embedded coordinates preserves that
kernel as the span of the projected normal. -/
theorem projected_kernel (B : E →ₗ[ℝ] F) (T : K →ₗ[ℝ] E) (z : K)
    (hT : Function.Injective T) (hB : LinearMap.ker B = ℝ ∙ T z) :
    LinearMap.ker (B.comp T) = ℝ ∙ z := by
  ext x
  change T x ∈ LinearMap.ker B ↔ x ∈ ℝ ∙ z
  rw [hB, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hT ?_⟩
    rw [map_smul, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨c, (T.map_smul c z).symm⟩

/-- The ray map in the projected coordinates has codimension-one
kernel complement, yielding the rank step of the cone projection. -/
theorem projected_range_finrank [FiniteDimensional ℝ K] (B : E →ₗ[ℝ] F)
    (T : K →ₗ[ℝ] E) (z : K) (hz : z ≠ 0)
    (hT : Function.Injective T) (hB : LinearMap.ker B = ℝ ∙ T z) :
    Module.finrank ℝ (LinearMap.range (B.comp T)) = Module.finrank ℝ K - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (B.comp T)
  rw [projected_kernel B T z hT hB, finrank_span_singleton hz] at h
  omega

end QatlibQuantumEntanglement.Papers.ConeProj21
