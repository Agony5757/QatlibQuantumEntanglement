module

public import QatlibQuantumEntanglement.Papers.PPTCompose26.Composition.SpecialFamilies
public import Mathlib.Analysis.Matrix.Spectrum
public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Uniform distance to complete positivity

Kian, arXiv:2506.03773v2, Theorem 2.1, Eqs. (2.1)–(2.2) and Proposition 2.4.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CpDistance25

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition
open scoped ComplexOrder Kronecker

abbrev FiniteMap (m n : ℕ) := Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ

/-- The source uses the unnormalized Choi matrix, so the trace-identity
correction adds the same scalar to every Choi eigenvalue. -/
noncomputable def choi {m n : ℕ} (Φ : FiniteMap m n) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  refMap (Fin m) Φ (pureState (omegaVec m))

/-- The rectangular-dimension trace-identity map used in Theorem 2.1. -/
noncomputable def traceIdentity (m n : ℕ) : FiniteMap m n where
  toFun X := X.trace • 1
  map_add' X Y := by rw [Matrix.trace_add, add_smul]
  map_smul' c X := by rw [Matrix.trace_smul, smul_smul]; rfl

/-- The trace-identity Choi matrix is the full identity, including for different
input and output dimensions. -/
theorem choi_traceIdentity (m n : ℕ) : choi (traceIdentity m n) = 1 := by
  have heq : choi (traceIdentity m n) =
      partialTraceSys (pureState (omegaVec m)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rfl
  rw [heq, partialTraceSys_pureState_omegaVec, Matrix.one_kronecker_one]

/-- The Choi correction is the scalar identity shift computed in the paper. -/
theorem choi_uniformCorrection {m n : ℕ} (Φ : FiniteMap m n) (k : ℝ) :
    choi (Φ + (k : ℂ) • traceIdentity m n) = choi Φ + (k : ℂ) • 1 := by
  simp only [choi, refMap_add, refMap_smul]
  change choi Φ + (k : ℂ) • choi (traceIdentity m n) = _
  rw [choi_traceIdentity]
  rfl

/-- Equation (2.1). A nonnegative uniform correction dominates the
original map on every positive input. -/
theorem uniformCorrection_order {m n : ℕ} (Φ : FiniteMap m n) (k : ℝ) (hk : 0 ≤ k)
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosSemidef) :
    ((Φ + (k : ℂ) • traceIdentity m n) X - Φ X).PosSemidef := by
  change (Φ X + (k : ℂ) • (X.trace • 1) - Φ X).PosSemidef
  rw [add_sub_cancel_left, smul_smul]
  exact Matrix.PosSemidef.one.smul (mul_nonneg (Complex.zero_le_real.mpr hk) hX.trace_nonneg)

private theorem posSemidef_shift_iff {I : Type*} [Fintype I] [DecidableEq I]
    {W : Matrix I I ℂ} (hW : W.IsHermitian) (k : ℝ) :
    (W + (k : ℂ) • 1).PosSemidef ↔ ∀ i, 0 ≤ hW.eigenvalues i + k := by
  let U := hW.eigenvectorUnitary
  let e : I → ℂ := fun i => (hW.eigenvalues i : ℂ)
  let shifted : I → ℂ := fun i => ((hW.eigenvalues i + k : ℝ) : ℂ)
  have hspec : W = Unitary.conjStarAlgAut ℂ _ U (diagonal e) := hW.spectral_theorem
  have hdiag : diagonal shifted = diagonal e + (k : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [shifted, e]
    · simp [shifted, e, Matrix.diagonal, hij]
  have hshift : W + (k : ℂ) • 1 = Unitary.conjStarAlgAut ℂ _ U (diagonal shifted) := by
    rw [hdiag, map_add, map_smul, map_one, ← hspec]
  rw [hshift, Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]
  simp only [shifted, Complex.zero_le_real]

/-- Theorem 2.1. For any minimizing spectral index, the corrected map is
completely positive exactly at and above the negative of the least eigenvalue. -/
theorem isCompletelyPositive_uniformCorrection_iff {m n : ℕ}
    (Φ : FiniteMap m n) (hΦ : (choi Φ).IsHermitian) (j : Fin m × Fin n)
    (hmin : ∀ i, hΦ.eigenvalues j ≤ hΦ.eigenvalues i) (k : ℝ) :
    IsCompletelyPositive (Φ + (k : ℂ) • traceIdentity m n) ↔ -hΦ.eigenvalues j ≤ k := by
  rw [isCompletelyPositive_iff_choi]
  change (choi (Φ + (k : ℂ) • traceIdentity m n)).PosSemidef ↔ _
  rw [choi_uniformCorrection, posSemidef_shift_iff hΦ]
  constructor
  · intro h
    linarith [h j]
  · intro h i
    linarith [hmin i]

/-- The source's least nonnegative uniform CP correction and its spectral
formula. Positive dimensions ensure the least Choi eigenvalue has an index. -/
theorem exists_least_uniformCorrection {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Φ : FiniteMap m n) (hΦ : (choi Φ).IsHermitian) :
    ∃ j : Fin m × Fin n, (∀ i, hΦ.eigenvalues j ≤ hΦ.eigenvalues i) ∧
      IsLeast {k : ℝ | 0 ≤ k ∧ IsCompletelyPositive (Φ + (k : ℂ) • traceIdentity m n)}
        (max 0 (-hΦ.eigenvalues j)) := by
  let : Nonempty (Fin m × Fin n) := ⟨⟨⟨0, hm⟩, ⟨0, hn⟩⟩⟩
  obtain ⟨j, hmin⟩ := Finite.exists_min hΦ.eigenvalues
  have hcp k := isCompletelyPositive_uniformCorrection_iff Φ hΦ j hmin k
  exact ⟨j, hmin, ⟨le_max_left _ _, (hcp _).mpr (le_max_right _ _)⟩,
    fun _ hk => max_le hk.1 ((hcp _).mp hk.2)⟩

/-- The example's Choi matrix for transposition is exactly the tensor flip. -/
theorem choi_transposeMap_eq_flip (d : ℕ) :
    choi (transposeMap (Fin d)) =
      QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := Fin d) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [choi, pureState, omegaVec, Matrix.vecMulVec_apply,
    QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, Prod.ext_iff, eq_comm (a := j),
    ← ite_and, and_comm]

/-- In the qubit example the transpose Choi trace is two, so the printed
multiset with two positive and two negative unit eigenvalues cannot hold. -/
theorem qubit_transposeChoi_trace :
    (choi (transposeMap (Fin 2))).trace = 2 := by
  rw [choi_transposeMap_eq_flip]
  change (∑ i : Fin 2 × Fin 2, if i = i.swap then (1 : ℂ) else 0) = 2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

end QatlibQuantumEntanglement.Papers.CpDistance25
