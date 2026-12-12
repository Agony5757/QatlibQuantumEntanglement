module

public import QatlibQuantumEntanglement.Papers.CoarseUpb18.ProductRows
import QuantumInfo.ForMathlib.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unextendibility of the specialized four-by-four product family

The subspace test checks a finite collection of four-row minors.
The determinant checks and the partition coverage both run in Lean.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CoarseUpb18

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement
open scoped Kronecker ComplexOrder

private def pairCoord : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private def integerKet (isLeft : Bool) (i : Fin 9) (p : Fin 2 × Fin 2) : ℤ :=
  if isLeft then
    siteNumerator 0 (productLabels i 0) p.1 * siteNumerator 1 (productLabels i 1) p.2
  else
    siteNumerator 2 (productLabels i 2) p.1 * siteNumerator 3 (productLabels i 3) p.2

private def integerMinor (isLeft : Bool) (rows : Fin 4 → Fin 9) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => integerKet isLeft (rows i) (pairCoord j)

private def leftMinors : List (Fin 4 → Fin 9) :=
  [![0, 1, 3, 4], ![2, 5, 6, 7], ![0, 1, 5, 8], ![2, 3, 4, 8],
   ![0, 6, 7, 8], ![1, 3, 5, 6], ![1, 2, 4, 7], ![0, 2, 3, 5],
   ![0, 4, 5, 7], ![1, 4, 6, 8], ![3, 5, 7, 8], ![0, 2, 3, 6],
   ![0, 2, 4, 8], ![2, 3, 7, 8], ![0, 1, 4, 6], ![2, 5, 6, 8],
   ![3, 4, 6, 8], ![0, 1, 7, 8], ![0, 3, 6, 7], ![1, 2, 3, 6],
   ![1, 5, 7, 8], ![0, 2, 5, 7], ![0, 2, 6, 7], ![1, 3, 5, 8],
   ![1, 3, 6, 8], ![0, 4, 6, 8], ![2, 3, 5, 6], ![2, 4, 6, 8],
   ![0, 1, 3, 6], ![0, 1, 4, 8], ![0, 2, 5, 8], ![0, 2, 7, 8],
   ![0, 5, 7, 8], ![1, 5, 6, 8], ![2, 3, 4, 7], ![2, 3, 5, 8]]

private def rightMinors : List (Fin 4 → Fin 9) :=
  [![0, 1, 2, 3], ![4, 5, 6, 7], ![0, 1, 5, 8], ![2, 3, 4, 8],
   ![0, 6, 7, 8], ![1, 2, 5, 6], ![1, 2, 4, 7], ![0, 3, 4, 5],
   ![1, 3, 7, 8], ![0, 2, 5, 8], ![0, 3, 6, 7], ![0, 4, 6, 8],
   ![3, 5, 6, 8], ![0, 1, 2, 8], ![0, 1, 3, 6], ![0, 2, 5, 6],
   ![0, 3, 7, 8], ![1, 2, 6, 7], ![2, 4, 6, 8], ![3, 4, 5, 7],
   ![1, 5, 6, 8], ![3, 6, 7, 8], ![0, 1, 4, 5], ![0, 2, 3, 8],
   ![1, 2, 5, 8], ![0, 2, 6, 8], ![1, 2, 7, 8], ![3, 4, 7, 8],
   ![4, 5, 6, 8]]


private def hasNonzeroDet (isLeft : Bool) (rows : Fin 4 → Fin 9) : Bool :=
  decide ((integerMinor isLeft rows).det ≠ 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem leftMinors_nonzero : leftMinors.all (hasNonzeroDet true) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rightMinors_nonzero : rightMinors.all (hasNonzeroDet false) = true := by
  decide +kernel

private def hasMinor (candidates : List (Fin 4 → Fin 9)) (selected : Fin 9 → Bool) : Bool :=
  candidates.any fun rows => (List.ofFn rows).all selected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem minorCover :
    ∀ selected : Fin 9 → Bool,
      (hasMinor leftMinors selected || hasMinor rightMinors (fun i => !(selected i))) = true := by
  decide +kernel

private noncomputable def sideKet (isLeft : Bool) : Fin 9 → Fin 2 × Fin 2 → ℂ :=
  if isLeft then leftKet else rightKet

private def sideScale (isLeft : Bool) : ℤ := if isLeft then 65 else 425

private theorem cast_integerKet (isLeft : Bool) (i : Fin 9) (p : Fin 2 × Fin 2) :
    (integerKet isLeft i p : ℂ) = (sideScale isLeft : ℂ) * sideKet isLeft i p := by
  cases isLeft <;>
    norm_num [integerKet, sideScale, sideKet, leftKet, rightKet, prodVec, siteKet, siteDenominator] <;>
    ring

private theorem star_sideKet (isLeft : Bool) (i : Fin 9) (p : Fin 2 × Fin 2) :
    star (sideKet isLeft i p) = sideKet isLeft i p := by
  cases isLeft <;> simp [sideKet, leftKet, rightKet, prodVec, siteKet, star_mul, star_div₀, mul_comm]

private theorem minor_annihilator_eq_zero (isLeft : Bool) (rows : Fin 4 → Fin 9)
    (hdet : (integerMinor isLeft rows).det ≠ 0)
    (v : Fin 2 × Fin 2 → ℂ) (hv : ∀ i, star (sideKet isLeft (rows i)) ⬝ᵥ v = 0) :
    v = 0 := by
  let M := (integerMinor isLeft rows).map (Int.castRingHom ℂ)
  have hM : M.det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix (integerMinor isLeft rows)).det ≠ 0
    rw [← RingHom.map_det]
    change ((integerMinor isLeft rows).det : ℂ) ≠ 0
    exact_mod_cast hdet
  have hz : M *ᵥ (fun j => v (pairCoord j)) = 0 := by
    funext i
    change (∑ j, (integerKet isLeft (rows i) (pairCoord j) : ℂ) * v (pairCoord j)) = 0
    rw [pairCoord.sum_comp (fun p => (integerKet isLeft (rows i) p : ℂ) * v p)]
    simp_rw [cast_integerKet, mul_assoc, ← Finset.mul_sum]
    have heq := hv i
    unfold dotProduct at heq
    simp only [Pi.star_apply, star_sideKet] at heq
    rw [heq, mul_zero]
  have hv0 : (fun j => v (pairCoord j)) = 0 :=
    Matrix.mulVec_injective_of_det_ne_zero hM (by simpa only [Matrix.mulVec_zero] using hz)
  funext q
  obtain ⟨j, rfl⟩ := pairCoord.surjective q
  exact congrFun hv0 j

/-- The specialized nine rows are unextendible across the AB|CD cut of
Proposition 8. Every assignment of a zero overlap to one side leaves one
side with four linearly independent local rows. -/
theorem productRows_unextendible (u v : Fin 2 × Fin 2 → ℂ)
    (h : (productColumns leftKet rightKet)ᴴ *ᵥ prodVec u v = 0) :
    prodVec u v = 0 := by
  classical
  let pick (i : Fin 9) := decide (star (leftKet i) ⬝ᵥ u = 0)
  have hPair (i : Fin 9) : (star (leftKet i) ⬝ᵥ u) * (star (rightKet i) ⬝ᵥ v) = 0 := by
    rw [← productRows_overlap, h]
    rfl
  rcases Bool.or_eq_true_iff.mp (minorCover pick) with hLeft | hRight
  · obtain ⟨rows, hrows, hpicked⟩ := List.any_eq_true.mp hLeft
    have hd : (integerMinor true rows).det ≠ 0 :=
      of_decide_eq_true ((List.all_eq_true.mp leftMinors_nonzero) rows hrows)
    have hu : u = 0 := minor_annihilator_eq_zero true rows hd u fun i =>
      of_decide_eq_true ((List.all_eq_true.mp hpicked) (rows i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [hu]
    funext q
    exact zero_mul _
  · obtain ⟨rows, hrows, hpicked⟩ := List.any_eq_true.mp hRight
    have hd : (integerMinor false rows).det ≠ 0 :=
      of_decide_eq_true ((List.all_eq_true.mp rightMinors_nonzero) rows hrows)
    have hv : v = 0 := minor_annihilator_eq_zero false rows hd v fun i => by
      have hn := (List.all_eq_true.mp hpicked) (rows i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hu : star (leftKet (rows i)) ⬝ᵥ u ≠ 0 := by
        simpa only [pick, Bool.not_eq_true', decide_eq_false_iff_not] using hn
      exact (mul_eq_zero.mp (hPair (rows i))).resolve_left hu
    rw [hv]
    funext q
    exact mul_zero _

/-- The rank-seven complement in Eq. (26) is entangled across AB|CD. -/
theorem complement_entangled : ¬ IsSeparable complement :=
  complement_entangled_of_unextendible productRows_unextendible

/-- The same four-qubit state has no fully separable decomposition under
the finer A|B|CD grouping. -/
theorem complement_no_threeFactor_decomposition {S : Type*} [Fintype S]
    (A B : S → Matrix (Fin 2) (Fin 2) ℂ)
    (C : S → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ s, (A s).PosSemidef) (hB : ∀ s, (B s).PosSemidef) (hC : ∀ s, (C s).PosSemidef) :
    complement ≠ ∑ s, (A s ⊗ₖ B s) ⊗ₖ C s := by
  intro he
  apply complement_entangled
  rw [he]
  exact isSeparable_sum_kronecker _ _ (fun s => (hA s).PosSemidef_kronecker (hB s)) hC

end QatlibQuantumEntanglement.Papers.CoarseUpb18
