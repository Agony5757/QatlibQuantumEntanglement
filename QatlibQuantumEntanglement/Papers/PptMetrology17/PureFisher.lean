module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum

/-!
# Pure-state reduction of the quantum Fisher information

Equation (2) of Tóth and Vértesi, arXiv:1709.03995v4, in the
eigenbasis of the probe. The rank-one case reduces to four times the
squared amplitudes connecting the probe eigenvector to its orthogonal
complement.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptMetrology17

open Matrix
open scoped Kronecker

variable {I : Type*} [Fintype I]

/-- The spectral quantum Fisher information for the eigenvalues of the
probe and the matrix of the generator in its eigenbasis. A term with
zero denominator contributes zero. -/
noncomputable def spectralFisher (eigenvalues : I → ℝ) (G : Matrix I I ℂ) : ℝ :=
  2 * ∑ i, ∑ j, (eigenvalues i - eigenvalues j) ^ 2 /
    (eigenvalues i + eigenvalues j) * Complex.normSq (G i j)

/-- For the spectrum of a pure probe, Eq. (2) is four times the sum of
squared generator amplitudes leaving the populated eigenvector. -/
theorem spectralFisher_pure [DecidableEq I] (p : I) (G : Matrix I I ℂ)
    (hG : G.IsHermitian) :
    spectralFisher (fun i => if i = p then 1 else 0) G =
      4 * ∑ j ∈ Finset.univ.erase p, Complex.normSq (G j p) := by
  classical
  have hcoe (i : I) : Complex.normSq (G p i) = Complex.normSq (G i p) := by
    have h := congrArg (fun H : Matrix I I ℂ => H i p) hG.eq
    rw [← h, Matrix.conjTranspose_apply]
    exact (Complex.normSq_conj _).symm
  unfold spectralFisher
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have hrow : ∀ i ∈ Finset.univ.erase p,
      (∑ j, ((if i = p then 1 else 0 : ℝ) - (if j = p then 1 else 0)) ^ 2 /
        ((if i = p then 1 else 0) + (if j = p then 1 else 0)) *
          Complex.normSq (G i j)) = Complex.normSq (G i p) := by
    intro i hi
    have hip := (Finset.mem_erase.mp hi).1
    rw [Finset.sum_eq_single p]
    · norm_num [hip]
    · intro j _ hj
      simp [hip, hj]
    · simp
  rw [Finset.sum_congr rfl hrow]
  have hp :
      (∑ j, ((if p = p then 1 else 0 : ℝ) - (if j = p then 1 else 0)) ^ 2 /
        ((if p = p then 1 else 0) + (if j = p then 1 else 0)) *
          Complex.normSq (G p j)) = ∑ j ∈ Finset.univ.erase p, Complex.normSq (G j p) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    norm_num [(Finset.mem_erase.mp hj).1, hcoe]
  rw [hp]
  ring

private theorem sum_erase_eq_sum_ite [DecidableEq I] (f : I → ℝ) (p : I) :
    ∑ j ∈ Finset.univ.erase p, f j = ∑ j, if j = p then 0 else f j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have hsum : (∑ j ∈ Finset.univ.erase p, f j) =
      ∑ j ∈ Finset.univ.erase p, if j = p then 0 else f j :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  simpa using hsum

/-- Pure-product Fisher information is additive for the sum of the two local
generators. Each local probe is represented by its populated basis label. -/
theorem spectralFisher_pure_product {J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : I) (q : J) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralFisher (fun i => if i = (p, q) then 1 else 0)
      (A ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ B) =
    spectralFisher (fun i => if i = p then 1 else 0) A +
      spectralFisher (fun j => if j = q then 1 else 0) B := by
  have hG :
      (A ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ B).IsHermitian := by
    show (_ : Matrix (I × J) (I × J) ℂ).conjTranspose = _
    simp [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]
  rw [spectralFisher_pure (p, q) _ hG, spectralFisher_pure p A hA,
    spectralFisher_pure q B hB]
  simp only [sum_erase_eq_sum_ite]
  let f := fun i => if i = p then 0 else Complex.normSq (A i p)
  let g := fun j => if j = q then 0 else Complex.normSq (B j q)
  have hterm (x : I × J) :
      (if x = (p, q) then 0 else Complex.normSq
        ((A ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ B) x (p, q))) =
      (if x.2 = q then f x.1 else 0) + (if x.1 = p then g x.2 else 0) := by
    obtain ⟨i, j⟩ := x
    by_cases hi : i = p <;> by_cases hj : j = q <;>
      simp [hi, hj, f, g, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hf : (∑ x : I × J, if x.2 = q then f x.1 else 0) = ∑ i, f i := by
    rw [Fintype.sum_prod_type]
    simp
  have hg : (∑ x : I × J, if x.1 = p then g x.2 else 0) = ∑ j, g j := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp
  rw [hf, hg]
  change 4 * ((∑ i, f i) + ∑ j, g j) = 4 * (∑ i, f i) + 4 * ∑ j, g j
  exact mul_add _ _ _

/-- The local spin generator in the eigenbasis of an equally weighted
superposition of the two spin eigenstates. -/
noncomputable def spinInProbeBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1 / 2

private theorem spinInProbeBasis_isHermitian : spinInProbeBasis.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [spinInProbeBasis, Matrix.conjTranspose_apply]
  · norm_num [spinInProbeBasis, Matrix.conjTranspose_apply, h, Ne.symm h, map_ofNat]

/-- The two-qubit pure-product probe reaches the value two for the sum
of its local spin generators, the two-qubit value of Eq. (3). -/
theorem two_qubit_product_spin_fisher :
    spectralFisher (fun i : Fin 2 × Fin 2 => if i = (0, 0) then 1 else 0)
      (spinInProbeBasis ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinInProbeBasis) = 2 := by
  rw [spectralFisher_pure_product 0 0 _ _ spinInProbeBasis_isHermitian spinInProbeBasis_isHermitian]
  rw [spectralFisher_pure 0 _ spinInProbeBasis_isHermitian]
  rw [sum_erase_eq_sum_ite]
  norm_num [Fin.sum_univ_two, spinInProbeBasis, Complex.normSq_apply, Complex.div_re, Complex.div_im]

end QatlibQuantumEntanglement.Papers.PptMetrology17
