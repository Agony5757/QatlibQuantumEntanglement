module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Finite NPT subspaces from anti-diagonal constraints

Johnston, arXiv:1305.0257v2, Theorem 1 and the anti-diagonal construction.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NptSubspace13

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

private theorem psd_col_eq_zero_of_diag_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {X : Matrix I I ℂ} (hX : X.PosSemidef) {i : I} (hi : X i i = 0) (j : I) : X j i = 0 := by
  have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (X *ᵥ Pi.single i 1) = 0 := by
    rw [Matrix.mulVec_single_one]
    simpa [dotProduct, Pi.single_apply] using hi
  have hv := hX.dotProduct_mulVec_zero_iff.mp hq
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using congrFun hv j

/-- The computational coordinates on one matrix anti-diagonal. -/
def antiDiagonal (m n : ℕ) (s : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun i => i.1.val + i.2.val = s

/-- The linear space of amplitude arrays with every anti-diagonal sum zero. -/
def antiDiagonalKernel (m n : ℕ) : Submodule ℂ (Fin m × Fin n → ℂ) where
  carrier := {v | ∀ s, ∑ i ∈ antiDiagonal m n s, v i = 0}
  zero_mem' s := by simp
  add_mem' hx hy s := by
    simp only [Set.mem_ofPred_eq] at hx hy
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx s, hy s, add_zero]
  smul_mem' c _ hx s := by
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Pi.smul_apply, ← Finset.smul_sum, hx s, smul_zero]

/-- Every nonzero positive matrix with range in the anti-diagonal kernel
has nonpositive partial transpose, uniformly for all finite dimensions. -/
theorem not_ppt_of_range_le_antiDiagonalKernel {m n : ℕ}
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : ρ.PosSemidef) (hne : ρ ≠ 0)
    (hs : ∀ v, ρ *ᵥ v ∈ antiDiagonalKernel m n) :
    ¬ (partialTransposeRef ρ).PosSemidef := by
  classical
  intro hPT
  let candidates := Finset.univ.filter fun i : Fin m × Fin n => ρ i i ≠ 0
  have hex : candidates.Nonempty := by
    by_contra hempty
    have hdiag (i : Fin m × Fin n) : ρ i i = 0 := by
      by_contra hzero
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
    exact hne (Matrix.ext fun i j => psd_col_eq_zero_of_diag_eq_zero hρ (hdiag j) i)
  obtain ⟨p, hp, hmin⟩ := candidates.exists_min_image (fun i => i.1.val + i.2.val) hex
  have hp0 : ρ p p ≠ 0 := (Finset.mem_filter.mp hp).2
  let s := p.1.val + p.2.val
  have hpSum : p ∈ antiDiagonal m n s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcol := hs (Pi.single p 1)
  change ∀ d, ∑ i ∈ antiDiagonal m n d, (ρ *ᵥ Pi.single p 1) i = 0 at hcol
  have hsum : ∑ i ∈ antiDiagonal m n s, ρ i p = 0 := by
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hcol s
  have hq : ∃ q ∈ antiDiagonal m n s, q ≠ p ∧ ρ q p ≠ 0 := by
    by_contra hnot
    push Not at hnot
    rw [Finset.sum_eq_single_of_mem p hpSum (fun i hi hip => hnot i hi hip)] at hsum
    exact hp0 hsum
  obtain ⟨q, hqSum, hqp, hentry⟩ := hq
  have hsumEq : q.1.val + q.2.val = s := (Finset.mem_filter.mp hqSum).2
  have hfirst : q.1.val ≠ p.1.val := by
    intro heq
    apply hqp
    apply Prod.ext
    · exact Fin.ext heq
    · apply Fin.ext
      dsimp [s] at hsumEq
      omega
  have hlo (i : Fin m × Fin n) (hi : i.1.val + i.2.val < s) : ρ i i = 0 := by
    by_contra hnonzero
    have himem : i ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩
    exact (not_lt_of_ge (hmin _ himem)) hi
  let a := (p.1, q.2)
  let b := (q.1, p.2)
  have hptEntry : partialTransposeRef ρ a b = ρ q p := rfl
  rcases lt_or_gt_of_ne hfirst with hlt | hgt
  · have hb : b.1.val + b.2.val < s := by dsimp [s, b]; omega
    have hz := psd_col_eq_zero_of_diag_eq_zero hPT (i := b) (hlo b hb) a
    rw [hptEntry] at hz
    exact hentry hz
  · have ha : a.1.val + a.2.val < s := by dsimp [s, a] at *; omega
    have hz := psd_col_eq_zero_of_diag_eq_zero hPT (i := a) (hlo a ha) b
    have hadj := congrFun (congrFun hPT.isHermitian.eq a) b
    rw [Matrix.conjTranspose_apply, hz, star_zero, hptEntry] at hadj
    exact hentry hadj.symm

private def level {m n : ℕ} (i : Fin (m + 1) × Fin (n + 1)) : Fin (m + n + 1) :=
  ⟨i.1.val + i.2.val, by omega⟩

private def representative {m n : ℕ} (s : Fin (m + n + 1)) : Fin (m + 1) × Fin (n + 1) :=
  (⟨min s.val m, by omega⟩, ⟨s.val - min s.val m, by omega⟩)

private theorem level_representative {m n : ℕ} (s : Fin (m + n + 1)) :
    level (representative s) = s := by
  apply Fin.ext
  change min s.val m + (s.val - min s.val m) = s.val
  omega

private def antiDiagonalSums (m n : ℕ) :
    (Fin (m + 1) × Fin (n + 1) → ℂ) →ₗ[ℂ] Fin (m + n + 1) → ℂ where
  toFun v s := ∑ i ∈ antiDiagonal (m + 1) (n + 1) s.val, v i
  map_add' v w := by ext s; exact Finset.sum_add_distrib
  map_smul' c v := by
    ext s
    change (∑ i ∈ antiDiagonal (m + 1) (n + 1) s.val, c • v i) =
      c • ∑ i ∈ antiDiagonal (m + 1) (n + 1) s.val, v i
    rw [Finset.smul_sum]

private theorem antiDiagonalSums_surjective (m n : ℕ) :
    Function.Surjective (antiDiagonalSums m n) := by
  classical
  intro f
  let v : Fin (m + 1) × Fin (n + 1) → ℂ := fun i =>
    if i = representative (level i) then f (level i) else 0
  refine ⟨v, funext fun s => ?_⟩
  have hp : representative s ∈ antiDiagonal (m + 1) (n + 1) s.val := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val (level_representative s)⟩
  change (∑ i ∈ antiDiagonal (m + 1) (n + 1) s.val, v i) = f s
  rw [Finset.sum_eq_single_of_mem (representative s) hp]
  · simp [v, level_representative]
  · intro i hi hn
    have hlevel : level i = s := Fin.ext (Finset.mem_filter.mp hi).2
    simp only [v, hlevel, ite_eq_right hn]

private theorem antiDiagonalSums_ker (m n : ℕ) :
    (antiDiagonalSums m n).ker = antiDiagonalKernel (m + 1) (n + 1) := by
  ext v
  rw [LinearMap.mem_ker]
  change antiDiagonalSums m n v = 0 ↔
    ∀ s, ∑ i ∈ antiDiagonal (m + 1) (n + 1) s, v i = 0
  constructor
  · intro h s
    by_cases hs : s < m + n + 1
    · exact congrFun h ⟨s, hs⟩
    · apply Finset.sum_eq_zero
      intro i hi
      have heq : i.1.val + i.2.val = s := (Finset.mem_filter.mp hi).2
      omega
  · intro h
    funext s
    exact h s.val

/-- The constructed NPT subspace in local dimensions m+1 and n+1
has dimension m·n, as in Theorem 1. -/
theorem finrank_antiDiagonalKernel (m n : ℕ) :
    Module.finrank ℂ (antiDiagonalKernel (m + 1) (n + 1)) = m * n := by
  have hdim := (antiDiagonalSums m n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (antiDiagonalSums_surjective m n), finrank_top,
    antiDiagonalSums_ker, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdim
  have hcard : (m + 1) * (n + 1) = (m + n + 1) + m * n := by ring
  omega

/-- Theorem 1 for all positive local dimensions, indexed as successors. -/
theorem exists_npt_subspace (m n : ℕ) :
    ∃ S : Submodule ℂ (Fin (m + 1) × Fin (n + 1) → ℂ),
      Module.finrank ℂ S = m * n ∧
      ∀ ρ : Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → (∀ v, ρ *ᵥ v ∈ S) →
        ¬ (partialTransposeRef ρ).PosSemidef := by
  refine ⟨antiDiagonalKernel _ _, finrank_antiDiagonalKernel m n, ?_⟩
  intro ρ hρ ht hs
  apply not_ppt_of_range_le_antiDiagonalKernel hρ _ hs
  intro hz
  simp [hz] at ht

end QatlibQuantumEntanglement.Papers.NptSubspace13
