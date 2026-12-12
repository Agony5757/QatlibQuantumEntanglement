module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

/-!
# Product inputs to the extended correlation tensor

Equations (4)–(5) and Appendix C.1 of [LiEtAl2025] express the extended
correlation tensor of a product state as an outer product of augmented
local vectors.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoQubitPpt09

open Matrix
open scoped Kronecker

variable {ι κ p q r s X Y : Type*}

/-- The local vector formed by stacking the parameter vector and the
tensor product of a second parameter vector with the local coefficients. -/
def augmented (u : p → ℂ) (α : q → ℂ) (x : X → ℂ) : p ⊕ (q × X) → ℂ :=
  Sum.elim u (fun a => α a.1 * x a.2)

/-- The four blocks of the extended correlation tensor in Eq. (5). -/
def extended (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ)
    (x : X → ℂ) (y : Y → ℂ) (correlation : Matrix X Y ℂ) :
    Matrix (p ⊕ (q × X)) (r ⊕ (s × Y)) ℂ :=
  Matrix.of fun
    | .inl i, .inl j => u i * v j
    | .inl i, .inr j => u i * (β j.1 * y j.2)
    | .inr i, .inl j => (α i.1 * x i.2) * v j
    | .inr i, .inr j => (α i.1 * β j.1) * correlation i.2 j.2

private theorem trace_kronecker_pairing [Fintype ι] [Fintype κ]
    (A O : Matrix ι ι ℂ) (B P : Matrix κ κ ℂ) :
    ((A ⊗ₖ B) * (O ⊗ₖ P)).trace = (A * O).trace * (B * P).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- For a product of two trace-one matrices, the extended Bloch correlation
tensor factors into the augmented local vectors. The rescalings represent
`d_A / κ_A` and `d_B / κ_B` from Eq. (4). -/
theorem extended_product [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : A.trace = 1) (hB : B.trace = 1)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    extended u v α β
        (fun i => a * ((A ⊗ₖ B) * (O i ⊗ₖ (1 : Matrix κ κ ℂ))).trace)
        (fun j => b * ((A ⊗ₖ B) * ((1 : Matrix ι ι ℂ) ⊗ₖ P j)).trace)
        (Matrix.of fun i j => (a * b) * ((A ⊗ₖ B) * (O i ⊗ₖ P j)).trace) =
      vecMulVec (augmented u α (fun i => a * (A * O i).trace))
        (augmented v β (fun j => b * (B * P j).trace)) := by
  ext1 i j
  cases i <;> cases j <;>
    simp [extended, augmented, trace_kronecker_pairing, hA, hB, vecMulVec]
  ring

end QatlibQuantumEntanglement.Papers.TwoQubitPpt09
