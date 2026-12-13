module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The finite Jordan–Wigner extension step

ArXiv:2511.17764v1, §II C, Eqs. (14) and (16)–(17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MajoranaBell25

open Matrix
open scoped Kronecker
open QatlibQuantumEntanglement.Papers.FullBloch25 (observable)

abbrev QubitOp := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli X as the first new generator. -/
noncomputable def pauliX : QubitOp := observable ![1,0,0]

/-- Pauli Y prefixes the prior generators. -/
noncomputable def pauliY : QubitOp := observable ![0,1,0]

/-- Pauli Z as the other new generator. -/
noncomputable def pauliZ : QubitOp := observable ![0,0,1]

private theorem pauli_relations :
    pauliXᴴ = pauliX ∧ pauliYᴴ = pauliY ∧ pauliZᴴ = pauliZ ∧
    pauliX * pauliX = 1 ∧ pauliY * pauliY = 1 ∧ pauliZ * pauliZ = 1 ∧
    pauliX * pauliZ = -(pauliZ * pauliX) ∧
    pauliX * pauliY = -(pauliY * pauliX) ∧
    pauliZ * pauliY = -(pauliY * pauliZ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliX, pauliY, pauliZ, observable, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Complex.conj_I]

variable {I : Type*}

private theorem neg_kronecker (A : QubitOp) (B : Matrix I I ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.kroneckerMap_apply]

private theorem kronecker_neg (A : QubitOp) (B : Matrix I I ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.kroneckerMap_apply]

variable [Fintype I] [DecidableEq I]

/-- The two new generators are Hermitian involutions and anticommute. -/
theorem new_generators :
    let X := pauliX ⊗ₖ (1 : Matrix I I ℂ)
    let Z := pauliZ ⊗ₖ (1 : Matrix I I ℂ)
    Xᴴ = X ∧ Zᴴ = Z ∧ X * X = 1 ∧ Z * Z = 1 ∧ X * Z = -(Z * X) := by
  obtain ⟨hx, _, hz, hxx, _, hzz, hxz, _, _⟩ := pauli_relations
  dsimp only
  simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hx, hz, hxx, hzz,
    hxz, neg_kronecker]

/-- Prefixing a prior Hermitian involution by Pauli Y preserves both
properties and makes it anticommute with the two new generators. -/
theorem extend_generator (A : Matrix I I ℂ) (hA : Aᴴ = A) (hAA : A * A = 1) :
    let X := pauliX ⊗ₖ (1 : Matrix I I ℂ)
    let Z := pauliZ ⊗ₖ (1 : Matrix I I ℂ)
    let B := pauliY ⊗ₖ A
    Bᴴ = B ∧ B * B = 1 ∧ X * B = -(B * X) ∧ Z * B = -(B * Z) := by
  obtain ⟨_, hy, _, _, hyy, _, _, hxy, hzy⟩ := pauli_relations
  dsimp only
  simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hy, hA, hyy, hAA,
    hxy, hzy, neg_kronecker]

omit [DecidableEq I] in
/-- Prefixing two prior generators by Pauli Y preserves their
anticommutation. -/
theorem extend_anticommutation (A B : Matrix I I ℂ) (h : A * B = -(B * A)) :
    (pauliY ⊗ₖ A) * (pauliY ⊗ₖ B) = -((pauliY ⊗ₖ B) * (pauliY ⊗ₖ A)) := by
  obtain ⟨_, _, _, _, hy, _, _, _, _⟩ := pauli_relations
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hy, h, kronecker_neg]

end QatlibQuantumEntanglement.Papers.MajoranaBell25
