module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

/-!
# Realignment of symmetric bipartite states

Observation 1 and Eq. (7) of [TothGuhne2009] identify the realigned
operator after a row swap, the first-subsystem partial transpose, and
the matrix of correlations in the matrix-unit basis.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymWit09

open Matrix
open scoped Kronecker

variable {ι : Type*}

/-- Realignment in the product basis of Eq. (3). -/
def realign (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.1) (p.2, q.2)

/-- Partial transpose on the first subsystem, Eq. (2). -/
def partialTransposeFirst (ρ : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ρ (q.1, p.2) (p.1, q.2)

/-- The flip operator interchanges the two factors of a tensor product basis vector. -/
def flip [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.swap = q then 1 else 0

/-- The correlation matrix of Eq. (4) in the matrix-unit basis of Eq. (5). -/
def matrixUnitCorrelations [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => Matrix.trace
    (ρ * (Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ Matrix.single q.2 q.1 (1 : ℂ)))

/-- A matrix whose range is in the symmetric subspace satisfies the row-swap
identity of Eq. (6). On that subspace the three operators of Eq. (7) agree. -/
theorem realignment_of_symmetric [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ)
    (hρ : ∀ p q, ρ p.swap q = ρ p q) :
    flip * realign ρ = partialTransposeFirst ρ ∧
      partialTransposeFirst ρ = matrixUnitCorrelations ρ := by
  have hswap (p q : ι × ι) :
      ρ (p.2, q.1) (p.1, q.2) = ρ (q.1, p.2) (p.1, q.2) :=
    hρ (q.1, p.2) (p.1, q.2)
  constructor
  · ext1 p q
    simpa [flip, realign, partialTransposeFirst, Matrix.mul_apply, ite_mul] using hswap p q
  · ext1 p q
    simpa [matrixUnitCorrelations, partialTransposeFirst, Matrix.single_kronecker_single,
      Matrix.trace_mul_single] using (hswap p q).symm

end QatlibQuantumEntanglement.Papers.SymWit09
