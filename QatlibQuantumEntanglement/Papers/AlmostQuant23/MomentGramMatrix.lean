module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive finite Bell moment matrices

The moment matrix construction prior to Theorem 1 in arXiv:2309.06304v4.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AlmostQuant23

open Matrix
open scoped ComplexOrder

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Matrix whose columns are actions of the chosen words on the state. -/
def wordColumns (W : I → Matrix K K ℂ) (ψ : K → ℂ) : Matrix K I ℂ :=
  fun k i => (W i *ᵥ ψ) k

/-- The finite moment matrix, in the order of the selected words. -/
def moment (W : I → Matrix K K ℂ) (ψ : K → ℂ) : Matrix I I ℂ :=
  (wordColumns W ψ)ᴴ * wordColumns W ψ

/-- Every genuine finite operator and state model supplies a positive
semidefinite moment matrix. -/
theorem moment_posSemidef (W : I → Matrix K K ℂ) (ψ : K → ℂ) :
    (moment W ψ).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype I] in
/-- Its entries are expectations of the corresponding word products. -/
theorem moment_apply (W : I → Matrix K K ℂ) (ψ : K → ℂ) (i j : I) :
    moment W ψ i j = star ψ ⬝ᵥ (((W i)ᴴ * W j) *ᵥ ψ) := by
  have h : moment W ψ i j = star (W i *ᵥ ψ) ⬝ᵥ (W j *ᵥ ψ) := by
    simp only [moment, wordColumns, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]
    rfl
  rw [h, star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec]

omit [Fintype I] in
/-- Equal operator products impose equal matrix entries exactly. -/
theorem moment_equal_of_word_product (W : I → Matrix K K ℂ) (ψ : K → ℂ)
    (i j a b : I) (h : (W i)ᴴ * W j = (W a)ᴴ * W b) :
    moment W ψ i j = moment W ψ a b := by
  simp only [moment_apply, h]

omit [Fintype I] in
/-- A normalized state gives moment one at the empty word. -/
theorem moment_identity [DecidableEq K] (W : I → Matrix K K ℂ) (ψ : K → ℂ) (i : I)
    (hW : W i = 1) (hn : star ψ ⬝ᵥ ψ = 1) :
    moment W ψ i i = 1 := by
  simpa [moment_apply, hW] using hn

end QatlibQuantumEntanglement.Papers.AlmostQuant23
