module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Grouped powers of bipartite operators

Collect all first subsystems and all second subsystems into two
registers when taking powers of a bipartite matrix.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers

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

/-- Strict positivity is preserved at every number of grouped copies. -/
theorem tensorPower_posDef {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.PosDef) (n : ℕ) : (tensorPower X n).PosDef := by
  induction n with
  | zero =>
    have h : tensorPower X 0 = 1 := by
      ext p q
      classical
      simp [tensorPower, Matrix.one_apply, Subsingleton.elim p q]
    rw [h]
    exact Matrix.PosDef.one
  | succ n ih =>
    exact (hX.kronecker ih).submatrix (copyEquiv n).injective

end QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
