module

public import QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Four-qubit product rows and the normalized complement

Chen, Wang, Shen, Sun and Zhao, arXiv:1810.08932v1, Proposition 8 and
Eqs. (13), (19), (26). Each local angle is given a rational
unit-vector specialization.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CoarseUpb18

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement
open scoped ComplexOrder

/-- The four local labels are 0, 1, the rotated vector, and its orthogonal vector. -/
def productLabels : Fin 9 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 2], ![0, 1, 2, 0], ![0, 2, 0, 1],
    ![1, 1, 0, 2], ![1, 2, 1, 0], ![1, 0, 2, 1],
    ![2, 0, 0, 0], ![2, 1, 1, 1], ![3, 3, 3, 3]]

/-- Integer numerators of the rotated unit vectors, by site and label. -/
def siteNumerator : Fin 4 → Fin 4 → Fin 2 → ℤ :=
  ![![![5, 0], ![0, 5], ![3, 4], ![4, -3]],
    ![![13, 0], ![0, 13], ![5, 12], ![12, -5]],
    ![![17, 0], ![0, 17], ![8, 15], ![15, -8]],
    ![![25, 0], ![0, 25], ![7, 24], ![24, -7]]]

/-- Local normalization denominators in the rational specialization. -/
def siteDenominator : Fin 4 → ℤ := ![5, 13, 17, 25]

/-- The local coordinates at a selected site and label. -/
noncomputable def siteKet (s r : Fin 4) (i : Fin 2) : ℂ :=
  (siteNumerator s r i : ℂ) / (siteDenominator s : ℂ)

/-- The nine product rows in the AB factor. -/
noncomputable def leftKet (i : Fin 9) : Fin 2 × Fin 2 → ℂ :=
  prodVec (siteKet 0 (productLabels i 0)) (siteKet 1 (productLabels i 1))

/-- The nine product rows in the CD factor. -/
noncomputable def rightKet (i : Fin 9) : Fin 2 × Fin 2 → ℂ :=
  prodVec (siteKet 2 (productLabels i 2)) (siteKet 3 (productLabels i 3))

private def orthogonalLabel : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private theorem siteKet_dot_self (s r : Fin 4) : star (siteKet s r) ⬝ᵥ siteKet s r = 1 := by
  fin_cases s <;> fin_cases r <;>
    norm_num [siteKet, siteNumerator, siteDenominator, dotProduct, Fin.sum_univ_two]

private theorem siteKet_dot_orthogonal (s r : Fin 4) :
    star (siteKet s r) ⬝ᵥ siteKet s (orthogonalLabel r) = 0 := by
  fin_cases s <;> fin_cases r <;>
    norm_num [siteKet, siteNumerator, siteDenominator, orthogonalLabel, dotProduct, Fin.sum_univ_two]

private theorem productLabels_orthogonal :
    ∀ i j : Fin 9, i ≠ j → ∃ s : Fin 4,
      productLabels j s = orthogonalLabel (productLabels i s) := by
  decide

private theorem prodVec_gram {A B : Type*} [Fintype A] [Fintype B]
    (x u : A → ℂ) (y v : B → ℂ) :
    star (prodVec x y) ⬝ᵥ prodVec u v =
      (star x ⬝ᵥ u) * (star y ⬝ᵥ v) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [prodVec, Pi.star_apply, star_mul]
  ring

/-- The nine rows in Eq. (19) are orthonormal after this specialization. -/
theorem productRows_orthonormal :
    (productColumns leftKet rightKet)ᴴ * productColumns leftKet rightKet = 1 := by
  ext1 i j
  change (star (prodVec (leftKet i) (rightKet i)) ⬝ᵥ prodVec (leftKet j) (rightKet j)) =
    (1 : Matrix (Fin 9) (Fin 9) ℂ) i j
  rw [prodVec_gram]
  simp only [leftKet, rightKet, prodVec_gram]
  by_cases hij : i = j
  · subst j
    simp only [siteKet_dot_self, mul_one, Matrix.one_apply, ite_true]
  · simp only [Matrix.one_apply, hij, ite_false]
    obtain ⟨s, hs⟩ := productLabels_orthogonal i j hij
    have hzero (k : Fin 4) (hk : productLabels j k = orthogonalLabel (productLabels i k)) :
        star (siteKet k (productLabels i k)) ⬝ᵥ siteKet k (productLabels j k) = 0 := by
      rw [hk, siteKet_dot_orthogonal]
    fin_cases s
    · rw [hzero 0 hs, zero_mul, zero_mul]
    · rw [hzero 1 hs, mul_zero, zero_mul]
    · rw [hzero 2 hs, zero_mul, mul_zero]
    · rw [hzero 3 hs, mul_zero, mul_zero]

/-- Pairing a product vector with a row factors across the AB|CD cut. -/
theorem productRows_overlap (u v : Fin 2 × Fin 2 → ℂ) (i : Fin 9) :
    ((productColumns leftKet rightKet)ᴴ *ᵥ prodVec u v) i =
      (star (leftKet i) ⬝ᵥ u) * (star (rightKet i) ⬝ᵥ v) :=
  prodVec_gram (leftKet i) u (rightKet i) v

/-- The normalized complementary projector of Eq. (26), in the AB|CD cut. -/
noncomputable def complement :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  complementState leftKet rightKet

/-- The dimension factor in Eq. (26) is 1/7. -/
theorem complement_eq :
    complement = (1 / 7 : ℂ) •
      (1 - ∑ i : Fin 9, pureState (prodVec (leftKet i) (rightKet i))) := by
  norm_num [complement, complementState, Fintype.card_prod, one_div]

/-- The normalized complement is positive before and after partial transpose. -/
theorem complement_ppt_density :
    complement.PosSemidef ∧ complement.trace = 1 ∧
      (partialTransposeRef complement).PosSemidef :=
  complementState_ppt_density leftKet rightKet productRows_orthonormal (by decide)

/-- The complementary projector in Eq. (26) has rank seven. -/
theorem complement_rank : complement.rank = 7 := by
  have h := complementState_rank leftKet rightKet productRows_orthonormal (by decide)
  simpa [complement, Fintype.card_prod] using h

/-- Across AB|CD, unextendibility makes the complement a PPT entangled state. -/
theorem complement_entangled_of_unextendible
    (h : ∀ u v : Fin 2 × Fin 2 → ℂ,
      (productColumns leftKet rightKet)ᴴ *ᵥ prodVec u v = 0 → prodVec u v = 0) :
    ¬ IsSeparable complement :=
  complementState_not_separable leftKet rightKet productRows_orthonormal (by decide) h

/-- Replace the selected row coordinates by the corresponding column coordinates. -/
def transposeIndices (s : Fin 4 → Bool) (p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  ((if s 0 then q.1.1 else p.1.1, if s 1 then q.1.2 else p.1.2),
    (if s 2 then q.2.1 else p.2.1, if s 3 then q.2.2 else p.2.2))

/-- Transpose on any selected set of the four local factors. -/
def partialTransposeSites (s : Fin 4 → Bool)
    (X : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun p q => X (transposeIndices s p q) (transposeIndices s q p)

private theorem star_siteKet (s r : Fin 4) (i : Fin 2) :
    star (siteKet s r i) = siteKet s r i := by
  simp [siteKet, star_div₀]

/-- Equation (26) is fixed by every local partial transpose, including
the three party cuts of A|B|CD. -/
theorem partialTransposeSites_complement (s : Fin 4 → Bool) :
    partialTransposeSites s complement = complement := by
  rw [complement_eq]
  ext1 p q
  have hindex : transposeIndices s p q = transposeIndices s q p ↔ p = q := by
    rcases p with ⟨⟨pA, pB⟩, ⟨pC, pD⟩⟩
    rcases q with ⟨⟨qA, qB⟩, ⟨qC, qD⟩⟩
    cases ha : s 0 <;> cases hb : s 1 <;> cases hc : s 2 <;> cases hd : s 3 <;>
      simp [transposeIndices, ha, hb, hc, hd, Prod.mk.injEq, eq_comm]
  have hprojector (i : Fin 9) :
      pureState (prodVec (leftKet i) (rightKet i)) (transposeIndices s p q) (transposeIndices s q p) =
        pureState (prodVec (leftKet i) (rightKet i)) p q := by
    cases ha : s 0 <;> cases hb : s 1 <;> cases hc : s 2 <;> cases hd : s 3 <;>
      simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, prodVec, leftKet, rightKet, star_mul,
        star_siteKet, transposeIndices, ha, hb, hc, hd, Bool.false_eq_true, ite_false, ite_true] <;>
      ring
  simp only [partialTransposeSites, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.one_apply, hindex, hprojector]

end QatlibQuantumEntanglement.Papers.CoarseUpb18
