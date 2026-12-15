module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Qatlib.Papers.PPTCompose26.Composition.NonTrivial

/-!
# Local-unitary equivalence and its matrix reductions

Shen and Chen, arXiv:2504.02212v1, Theorem 6 and Lemma 7.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LocalUnitary25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped Kronecker

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Conjugation by a product operator on a bipartite matrix. -/
def localCongr (U : Matrix A A ℂ) (V : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  (U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ

omit [Fintype A] in
private theorem conjTranspose_map_star (U : Matrix A A ℂ) : (U.map star)ᴴ = Uᵀ := by
  ext1 i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem partialTranspose_localCongr_kronecker
    (U P : Matrix A A ℂ) (V Q : Matrix B B ℂ) :
    partialTransposeRef (localCongr U V (P ⊗ₖ Q)) =
      localCongr (U.map star) V (partialTransposeRef (P ⊗ₖ Q)) := by
  simp only [localCongr, Matrix.conjTranspose_kronecker, conjTranspose_map_star,
    ← Matrix.mul_kronecker_mul, partialTransposeRef_kronecker, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose, Matrix.mul_assoc]

/-- Local conjugation passes through partial transpose by conjugating the
local matrix on the reference subsystem entrywise. -/
theorem partialTranspose_localCongr [DecidableEq A]
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRef (localCongr U V X) =
      localCongr (U.map star) V (partialTransposeRef X) := by
  conv_lhs => rw [sum_single_kronecker_block X]
  conv_rhs => rw [sum_single_kronecker_block X]
  simp only [localCongr, Matrix.mul_sum, Matrix.sum_mul, partialTransposeRef_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    partialTranspose_localCongr_kronecker U (Matrix.single i j 1) V (block X i j)

variable [DecidableEq A] [DecidableEq B]

/-- Existence of a pair of local unitaries transporting one bipartite matrix to the other. -/
def LocallyUnitaryEquivalent (X Y : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup A ℂ, ∃ V : Matrix.unitaryGroup B ℂ, Y = localCongr U.val V.val X

private theorem map_star_unitary (U : Matrix.unitaryGroup A ℂ) :
    U.val.map star ∈ Matrix.unitaryGroup A ℂ :=
  Matrix.map_star_mem_unitaryGroup_iff.mpr U.property

private theorem equiv_partialTranspose_forward {X Y : Matrix (A × B) (A × B) ℂ}
    (h : LocallyUnitaryEquivalent X Y) :
    LocallyUnitaryEquivalent (partialTransposeRef X) (partialTransposeRef Y) := by
  obtain ⟨U, V, rfl⟩ := h
  exact ⟨⟨U.val.map star, map_star_unitary U⟩, V, partialTranspose_localCongr U.val V.val X⟩

/-- The NPT-state reduction in Lemma 7(i) preserves and reflects local-unitary equivalence. -/
theorem locallyUnitaryEquivalent_partialTranspose_iff (X Y : Matrix (A × B) (A × B) ℂ) :
    LocallyUnitaryEquivalent (partialTransposeRef X) (partialTransposeRef Y) ↔
      LocallyUnitaryEquivalent X Y :=
  ⟨fun h => by simpa only [partialTransposeRef_involutive] using equiv_partialTranspose_forward h,
    equiv_partialTranspose_forward⟩

/-- Rescaling an operator and adding a scalar identity on the common bipartite space. -/
def affineShift (α β : ℝ) (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (α : ℂ) • X + (β : ℂ) • 1

private theorem localCongr_affineShift (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) (α β : ℝ) :
    localCongr U.val V.val (affineShift α β X) = affineShift α β (localCongr U.val V.val X) := by
  have hu := Matrix.mem_unitaryGroup_iff.mp U.property
  have hv := Matrix.mem_unitaryGroup_iff.mp V.property
  rw [Matrix.star_eq_conjTranspose] at hu hv
  have h : (U.val ⊗ₖ V.val) * (U.val ⊗ₖ V.val)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu, hv, one_kronecker_one]
  unfold localCongr affineShift
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, h]

/-- A common nonzero scaling and scalar identity shift preserve and
reflect local-unitary equivalence. This includes the witness-to-state
and state-to-separable-state affine reductions in Lemma 7. -/
theorem locallyUnitaryEquivalent_affineShift_iff (X Y : Matrix (A × B) (A × B) ℂ)
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    LocallyUnitaryEquivalent (affineShift α β X) (affineShift α β Y) ↔
      LocallyUnitaryEquivalent X Y := by
  have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  constructor
  · rintro ⟨U, V, he⟩
    rw [localCongr_affineShift] at he
    have hc := add_right_cancel he
    refine ⟨U, V, ?_⟩
    ext1 i j
    exact mul_left_cancel₀ hαC (congrFun₂ hc i j)
  · rintro ⟨U, V, rfl⟩
    exact ⟨U, V, (localCongr_affineShift U V X α β).symm⟩

end QatlibQuantumEntanglement.Papers.LocalUnitary25
