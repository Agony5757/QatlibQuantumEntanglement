module

public import QatlibQuantumEntanglement.Papers.TensorWit14.Detection
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.BigOperators

/-!
# Spanning by zero-expectation product vectors

Theorem 3 of [RutkowskiHorodecki2014] lifts a spanning family of
zero-expectation product vectors using the two ancillary bases.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TensorWit14

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones

variable {α ι κ β : Type*}

/-- Product vectors whose rank-one operator has zero trace pairing with
the given witness, as in the definition preceding Theorem 3. -/
def zeroProducts [Fintype ι] [Fintype κ]
    (W : Matrix (ι × κ) (ι × κ) ℂ) : Set ((ι × κ) → ℂ) :=
  {z | (∃ (x : ι → ℂ) (y : κ → ℂ), z = fun p => x p.1 * y p.2) ∧
    (W * Matrix.vecMulVec z (star z)).trace = 0}

/-- The zero-expectation product vectors span the full bipartite space. -/
def HasSpanningProperty [Fintype ι] [Fintype κ]
    (W : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  Submodule.span ℂ (zeroProducts W) = ⊤

private def liftVector [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    ((ι × κ) → ℂ) →ₗ[ℂ] (((α × ι) × (κ × β)) → ℂ) where
  toFun z p := if p.1.1 = a ∧ p.2.2 = b then z (p.1.2, p.2.1) else 0
  map_add' x y := by
    funext p
    by_cases h : p.1.1 = a ∧ p.2.2 = b <;> simp [h]
  map_smul' c x := by
    funext p
    by_cases h : p.1.1 = a ∧ p.2.2 = b <;> simp [h]

private theorem rankOne_lift [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (z : (ι × κ) → ℂ) :
    Matrix.vecMulVec (liftVector a b z) (star (liftVector a b z)) =
      extend (Matrix.single a a 1) (Matrix.vecMulVec z (star z)) (Matrix.single b b 1) := by
  ext1 p q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, extend, Matrix.of_apply,
    Matrix.single_apply, liftVector, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [eq_comm (a := a) (b := p.1.1), eq_comm (a := a) (b := q.1.1),
    eq_comm (a := b) (b := p.2.2), eq_comm (a := b) (b := q.2.2)]
  by_cases hpA : p.1.1 = a <;> by_cases hpB : p.2.2 = b <;>
    by_cases hqA : q.1.1 = a <;> by_cases hqB : q.2.2 = b <;>
    simp [hpA, hpB, hqA, hqB]

/-- Spanning by zero-expectation product vectors passes to the tensor
extension across the enlarged bipartition. -/
theorem extend_hasSpanningProperty [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hW : HasSpanningProperty W) : HasSpanningProperty (extend P W Q) := by
  classical
  let T := Submodule.span ℂ (zeroProducts (extend P W Q))
  have hle (a : α) (b : β) : Submodule.span ℂ (zeroProducts W) ≤ T.comap (liftVector a b) := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨x, y, rfl⟩, hz⟩
    apply Submodule.subset_span
    constructor
    · refine ⟨fun p => if p.1 = a then x p.2 else 0,
        fun p => if p.2 = b then y p.1 else 0, ?_⟩
      funext p
      change (if p.1.1 = a ∧ p.2.2 = b then x p.1.2 * y p.2.1 else 0) = _
      by_cases ha : p.1.1 = a <;> by_cases hb : p.2.2 = b <;> simp [ha, hb]
    · rw [rankOne_lift, trace_extend_mul_extend, hz, mul_zero, zero_mul]
  change T = ⊤
  apply top_unique
  intro z _
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem T fun p _ => ?_
  have hv : Pi.single (p.1.2, p.2.1) (z p) ∈ Submodule.span ℂ (zeroProducts W) := by
    rw [show Submodule.span ℂ (zeroProducts W) = ⊤ from hW]
    exact Submodule.mem_top
  have hm := hle p.1.1 p.2.2 hv
  have he : liftVector p.1.1 p.2.2 (Pi.single (p.1.2, p.2.1) (z p)) = Pi.single p (z p) := by
    funext q
    change (if q.1.1 = p.1.1 ∧ q.2.2 = p.2.2 then
      (@Pi.single (ι × κ) (fun _ => ℂ) _ _ (p.1.2, p.2.1) (z p)) (q.1.2, q.2.1) else 0) = _
    by_cases h : q = p
    · subst q
      simp
    · rw [Pi.single_eq_of_ne h]
      by_cases hp : q.1.1 = p.1.1 ∧ q.2.2 = p.2.2
      · have hcore : (q.1.2, q.2.1) ≠ (p.1.2, p.2.1) := fun hh =>
          h (Prod.ext (Prod.ext hp.1 (congrArg Prod.fst hh))
            (Prod.ext (congrArg Prod.snd hh) hp.2))
        simp [hp, Pi.single_eq_of_ne hcore]
      · simp [hp]
  exact he ▸ hm

/-- Under first-subsystem partial transpose, the left ancillary matrix
and the original bipartite operator are transposed on their left factors. -/
theorem partialTransposeRef_extend
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ) :
    partialTransposeRef (extend P W Q) = extend P.transpose (partialTransposeRef W) Q :=
  rfl

/-- The second part of Theorem 3 for the partially transposed witness. -/
theorem extend_partialTranspose_hasSpanningProperty
    [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hW : HasSpanningProperty (partialTransposeRef W)) :
    HasSpanningProperty (partialTransposeRef (extend P W Q)) := by
  rw [partialTransposeRef_extend]
  exact extend_hasSpanningProperty _ _ _ hW

end QatlibQuantumEntanglement.Papers.TensorWit14
