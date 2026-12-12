module

public import Qatlib.Foundations.PPTMatrix.OperatorCones.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
# PPT under tensor powers

The bipartition in Beigi and Shor, arXiv:0902.1806v2, §III, places all
copies of the first subsystem on one side and all second subsystems
on the other. Positivity and normalization are preserved by this regrouping.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptApprox09

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {A B : Type*}

/-- Separate the first bipartite copy from the remaining copies. -/
def copyEquiv (n : ℕ) :
    ((Fin (n + 1) → A) × (Fin (n + 1) → B)) ≃
      (A × B) × ((Fin n → A) × (Fin n → B)) :=
  ((Fin.consEquiv fun _ => A).symm.prodCongr (Fin.consEquiv fun _ => B).symm).trans
    (Equiv.prodProdProdComm _ _ _ _)

/-- Tensor powers, indexed by all copies of Alice's basis followed by all
copies of Bob's basis. The zero-copy matrix is the scalar one. -/
def tensorPower (X : Matrix (A × B) (A × B) ℂ) :
    (n : ℕ) → Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ
  | 0 => Matrix.of fun _ _ => 1
  | n + 1 => (X ⊗ₖ tensorPower X n).submatrix (copyEquiv n) (copyEquiv n)

private theorem copyEquiv_apply (n : ℕ) (p : (Fin (n + 1) → A) × (Fin (n + 1) → B)) :
    copyEquiv n p = ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2)) :=
  rfl

/-- Transposition on all first subsystems is the tensor power of the
single-copy partial transpose. -/
theorem partialTranspose_tensorPower (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    partialTransposeRef (tensorPower X n) = tensorPower (partialTransposeRef X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext p q
    simp only [tensorPower, partialTransposeRef_apply, Matrix.submatrix_apply,
      Matrix.kronecker_apply, copyEquiv_apply]
    rw [← ih, partialTransposeRef_apply]

variable [Fintype A] [Fintype B]

/-- Positivity is preserved by taking any number of copies. -/
theorem tensorPower_posSemidef {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.PosSemidef) (n : ℕ) : (tensorPower X n).PosSemidef := by
  induction n with
  | zero =>
    have h : tensorPower X 0 = 1 := by
      ext p q
      classical
      simp [tensorPower, Matrix.one_apply, Subsingleton.elim p q]
    rw [h]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    exact (hX.kronecker ih).submatrix (copyEquiv n)

/-- The trace of a grouped tensor power is the corresponding scalar power. -/
theorem trace_tensorPower (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    (tensorPower X n).trace = X.trace ^ n := by
  induction n with
  | zero =>
    have hcard : Fintype.card ((Fin 0 → A) × (Fin 0 → B)) = 1 := by simp
    simp [tensorPower, Matrix.trace, hcard]
  | succ n ih =>
    have htrace : (tensorPower X (n + 1)).trace = (X ⊗ₖ tensorPower X n).trace :=
      (Equiv.sum_comp (copyEquiv n) (fun i => (X ⊗ₖ tensorPower X n) i i))
    rw [htrace, Matrix.trace_kronecker, ih, pow_succ']

/-- The tensor powers used in §III are normalized PPT states in the
grouped bipartition whenever the input is a normalized PPT state. -/
theorem ppt_density_tensorPower {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.PosSemidef) (htrace : X.trace = 1) (hppt : (partialTransposeRef X).PosSemidef)
    (n : ℕ) :
    (tensorPower X n).PosSemidef ∧ (tensorPower X n).trace = 1 ∧
      (partialTransposeRef (tensorPower X n)).PosSemidef := by
  rw [trace_tensorPower, htrace, one_pow, partialTranspose_tensorPower]
  exact ⟨tensorPower_posSemidef hX n, rfl, tensorPower_posSemidef hppt n⟩

end QatlibQuantumEntanglement.Papers.PptApprox09
