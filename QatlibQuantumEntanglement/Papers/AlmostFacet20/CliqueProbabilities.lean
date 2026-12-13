module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Clique inequalities in the theta-set model

Ramanathan, arXiv:2004.07673v1, Definition 1 and Eq. (16).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AlmostFacet20

open scoped BigOperators

variable {V E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An event weight from the unit handle and a graph representation vector. -/
noncomputable def eventWeight (handle : E) (event : E) : ℝ :=
  ‖inner ℝ event handle‖ ^ 2

/-- The weighted clique sum in Eq. (16) is bounded by the handle norm squared,
including when the handle is unnormalized. -/
theorem clique_sum_le_norm_sq (adjacent : V → V → Prop) (C : Finset V)
    (hC : (C : Set V).Pairwise adjacent)
    (v : V → E) (hunit : ∀ i, ‖v i‖ = 1)
    (horth : ∀ i j, adjacent i j → inner ℝ (v i) (v j) = 0) (handle : E) :
    ∑ i ∈ C, eventWeight handle (v i) ≤ ‖handle‖ ^ 2 := by
  classical
  have hv : Orthonormal ℝ (fun i : ↥(C : Set V) => v i) := by
    exact ⟨fun i => hunit i, fun i j hij =>
      horth i j (hC i.property j.property (fun h => hij (Subtype.ext h)))⟩
  have h := hv.sum_inner_products_le (s := Finset.univ) handle
  rw [← Finset.sum_attach]
  simpa [eventWeight, Finset.univ_eq_attach] using h

/-- A normalized handle satisfies every clique inequality of the graph. -/
theorem clique_sum_le_one (adjacent : V → V → Prop) (C : Finset V)
    (hC : (C : Set V).Pairwise adjacent)
    (v : V → E) (hunit : ∀ i, ‖v i‖ = 1)
    (horth : ∀ i j, adjacent i j → inner ℝ (v i) (v j) = 0)
    (handle : E) (hh : ‖handle‖ = 1) :
    ∑ i ∈ C, eventWeight handle (v i) ≤ 1 := by
  simpa [hh] using clique_sum_le_norm_sq adjacent C hC v hunit horth handle

end QatlibQuantumEntanglement.Papers.AlmostFacet20
