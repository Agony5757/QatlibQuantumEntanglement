module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Projection rules of quantum inflation in matrix form

ArXiv:1909.10519v4, §IV, Eqs. (8a)–(8b): the noncommuting variables are complete families of
Hermitian projectors.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuantInflat19

open Matrix

/-- Projection rule (8a): a family `O i` with `O i * O j = δ_{ij} O i` consists of idempotents. -/
theorem family_idem {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (O : k → Matrix n n ℂ) (hO : ∀ i j, O i * O j = if i = j then O i else 0) :
    ∀ i, O i * O i = O i := by
  intro i
  simpa using hO i i

/-- Projection rule (8a), left-handed form: Hermiticity turns right orthogonality into
left orthogonality. -/
theorem family_left_ortho {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]
    (O : k → Matrix n n ℂ) (hH : ∀ i, (O i)ᴴ = O i)
    (hO : ∀ i j, O i * O j = if i = j then O i else 0) :
    ∀ i j, O j * O i = if i = j then O i else 0 := by
  intro i j
  have h : (O i * O j)ᴴ = O j * O i := by
    rw [Matrix.conjTranspose_mul, hH j, hH i]
  calc
    O j * O i = (O i * O j)ᴴ := h.symm
    _ = (if i = j then O i else 0)ᴴ := by rw [hO i j]
    _ = if i = j then O i else 0 := by
        by_cases hij : i = j
        · simp [hij, hH j]
        · simp [hij]

/-- Entrywise product of two diagonal two-by-two matrices. -/
theorem diagonal_mul_diagonal_apply (f g : Fin 2 → ℂ) (x y : Fin 2) :
    (Matrix.diagonal f * Matrix.diagonal g) x y = if x = y then f x * g x else 0 := by
  fin_cases x <;> fin_cases y <;> simp

/-- Two-outcome example: the projectors `|0⟩⟨0|` and `|1⟩⟨1|` satisfy rule (8a). -/
theorem diag_family_ortho (i j : Fin 2) :
    Matrix.diagonal (fun x : Fin 2 => if x = i then (1 : ℂ) else 0) *
        Matrix.diagonal (fun x : Fin 2 => if x = j then (1 : ℂ) else 0) =
      if i = j then Matrix.diagonal fun x => if x = i then (1 : ℂ) else 0 else 0 := by
  ext x y
  rw [diagonal_mul_diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hij : i = j
    · subst hij
      simp
    · have hnx : ¬ (x = i ∧ x = j) := fun h => hij (h.1.symm.trans h.2)
      by_cases hxi : x = i
      · simp [hxi, hij]
      · simp [hxi, hij]
  · by_cases hij : i = j
    · subst hij
      simp [hxy]
    · simp [hxy, hij]

/-- Projection rule (8b): the two-outcome family sums to the identity. -/
theorem diag_family_sum_one :
    (∑ i : Fin 2, Matrix.diagonal (fun x : Fin 2 => if x = i then (1 : ℂ) else 0)) = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp

end QatlibQuantumEntanglement.Papers.QuantInflat19
