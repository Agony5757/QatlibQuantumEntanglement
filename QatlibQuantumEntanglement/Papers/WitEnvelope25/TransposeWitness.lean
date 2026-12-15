module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Mathlib.Tactic.NormNum

/-!
# The nonlinear witness from the partial-transpose compression

Tangestaninejad and Karimipour, arXiv:2506.23262v3, Theorem 1 and Eqs. (2)
and (9). The symmetrized compression is positive on PPT inputs, including
every separable input.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitEnvelope25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {A B I : Type*}

/-- Equation (2) on paired local basis labels. Allow separate label maps
so the local dimensions can differ. -/
noncomputable def transposeWitness (a : I → A) (b : I → B)
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (2⁻¹ : ℂ) • (ρ (a i, b j) (a j, b i) + ρ (a j, b i) (a i, b j))

/-- Equation (2) is the average of a compression of the partial transpose
and its ordinary transpose. -/
theorem transposeWitness_eq_compression (a : I → A) (b : I → B)
    (ρ : Matrix (A × B) (A × B) ℂ) :
    let f := fun i => (a i, b i)
    let X := (partialTransposeRef ρ).submatrix f f
    transposeWitness a b ρ = (2⁻¹ : ℂ) • (X + X.transpose) := by
  ext i j
  change _ = (2⁻¹ : ℂ) • (ρ (a j, b i) (a i, b j) + ρ (a i, b j) (a j, b i))
  rw [transposeWitness, Matrix.of_apply, add_comm]

/-- The nonlinear witness matrix is positive for any PPT operator. -/
theorem transposeWitness_posSemidef_of_ppt (a : I → A) (b : I → B)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : (partialTransposeRef ρ).PosSemidef) :
    (transposeWitness a b ρ).PosSemidef := by
  rw [transposeWitness_eq_compression]
  have h := hρ.submatrix (fun i => (a i, b i))
  exact (h.add h.transpose).smul (by norm_num [Complex.le_def])

private theorem partialTranspose_posSemidef_of_separable [Finite A] [Finite B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsSeparable ρ) :
    (partialTransposeRef ρ).PosSemidef := by
  obtain ⟨N, X, Y, hX, hY, rfl⟩ := hρ
  have h :
      partialTransposeRef (∑ i, X i ⊗ₖ Y i) = ∑ i, (X i).transpose ⊗ₖ Y i := by
    ext i j
    simp only [partialTransposeRef_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => (hX i).transpose.kronecker (hY i)

/-- Theorem 1: the witness matrix is positive semidefinite on the separable cone. -/
theorem transposeWitness_posSemidef_of_separable [Finite A] [Finite B]
    (a : I → A) (b : I → B) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsSeparable ρ) :
    (transposeWitness a b ρ).PosSemidef :=
  transposeWitness_posSemidef_of_ppt a b (partialTranspose_posSemidef_of_separable hρ)

/-- A negative direction of the matrix rules out separability. -/
theorem not_separable_of_not_posSemidef_transposeWitness [Finite A] [Finite B]
    (a : I → A) (b : I → B) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ¬ (transposeWitness a b ρ).PosSemidef) : ¬ IsSeparable ρ :=
  fun h => hρ (transposeWitness_posSemidef_of_separable a b h)

/-- Equations (7)–(9): the symmetrized witness has the same quadratic
score as the linear partially transposed Schmidt projector. The weights
can be the square roots of the Schmidt probabilities. -/
theorem transposeWitness_weighted_score [Fintype I] (a : I → A) (b : I → B)
    (ρ : Matrix (A × B) (A × B) ℂ) (w : I → ℝ) :
    (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * transposeWitness a b ρ i j) =
      ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * ρ (a j, b i) (a i, b j) := by
  simp only [transposeWitness, Matrix.of_apply, smul_eq_mul]
  simp_rw [← mul_assoc, mul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ) * 2⁻¹) * ρ (a i, b j) (a j, b i)) =
        ∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ) * 2⁻¹) * ρ (a j, b i) (a i, b j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (w j : ℂ) (w i : ℂ)]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end QatlibQuantumEntanglement.Papers.WitEnvelope25
