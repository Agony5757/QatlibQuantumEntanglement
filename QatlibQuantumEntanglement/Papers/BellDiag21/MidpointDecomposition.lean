module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The class-I Bell diagonal midpoint

Bera, Wudarski, Sarbicki and Chruściński, arXiv:2112.15183v1,
Eqs. (30) and (36)–(38).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellDiag21

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

/-- The computational basis for two four-level systems. -/
abbrev Pair := Fin 4 × Fin 4

/-- The off-diagonal circulant entry for an unordered index pair. -/
noncomputable def pairWeight (i j : Fin 4) : ℝ :=
  if i.val % 2 = j.val % 2 then 3 / 2 else 1 / 2

/-- The Eq. (38) matrix, with a weighted antisymmetric block on each
unordered unequal pair of computational labels. -/
noncomputable def antisymmetricSummand : Matrix Pair Pair ℂ :=
  diagonal (fun p : Pair => (pairWeight p.1 p.2 : ℂ)) *
    (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip)

private theorem antisymmetricSummand_apply (p q : Pair) :
    antisymmetricSummand p q = (pairWeight p.1 p.2 : ℂ) *
      ((if p = q then 1 else 0) - if p = q.swap then 1 else 0) := by
  rw [antisymmetricSummand, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply]
  rfl

/-- The alternating maximally entangled ket in Eq. (37). -/
noncomputable def alternatingKet (p : Pair) : ℂ :=
  if p.1 = p.2 then (if p.1.val % 2 = 0 then -(1 / 2) else 1 / 2) else 0

/-- The circulant midpoint W[1/2,1/2,3/2,1/2] in the product basis. -/
noncomputable def midpointWitness : Matrix Pair Pair ℂ := fun p q =>
  if p = q then (if p.1 = p.2 then (1 / 2 : ℂ) else (pairWeight p.1 p.2 : ℂ))
  else if p.1 = p.2 ∧ q.1 = q.2 then -1 else 0

/-- The midpoint summand is positive, by diagonal congruence of the
positive complement of the flip. -/
theorem antisymmetricSummand_posSemidef : antisymmetricSummand.PosSemidef := by
  let w (p : Pair) : ℝ := pairWeight p.1 p.2
  let D : Matrix Pair Pair ℂ := diagonal fun p => (Real.sqrt (w p) : ℂ)
  have hw (p : Pair) : 0 ≤ w p := by
    dsimp only [w, pairWeight]
    split <;> norm_num
  have hsym (p : Pair) : w p.swap = w p := by simp [w, pairWeight, eq_comm]
  have heq (p q : Pair) :
      antisymmetricSummand p q =
        ((Dᴴ * (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip) * D :
          Matrix Pair Pair ℂ)) p q := by
    rw [antisymmetricSummand_apply]
    change (w p : ℂ) * _ = _
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.one_apply,
      QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal]
    have hs (p : Pair) : (Real.sqrt (w p) : ℂ) * (Real.sqrt (w p) : ℂ) = (w p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw p)]
    by_cases hpq : p = q
    · subst q
      by_cases hpp : p = p.swap
      · rw [ite_eq_left (rfl : p = p), ite_eq_left hpp, sub_self]
        simp
      · simp [hpp, hs p]
    · by_cases hswap : p = q.swap
      · subst p
        rw [ite_eq_right hpq, ite_eq_left (rfl : q.swap = q.swap), hsym, zero_sub]
        simp only [mul_neg, mul_one, neg_mul, hs q]
      · simp [hpq, hswap]
  rw [Matrix.ext heq]
  exact QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.one_sub_flip_posSemidef
    |>.conjTranspose_mul_mul_same D

/-- A diagonal computational ket lies in the kernel of Eq. (38). -/
theorem antisymmetricSummand_annihilates (i : Fin 4) :
    antisymmetricSummand *ᵥ Pi.single (i, i) 1 = 0 := by
  rw [Matrix.mulVec_single_one]
  ext p
  change antisymmetricSummand p (i,i) = 0
  simp [antisymmetricSummand_apply]

/-- The positive summand in the midpoint decomposition is singular. -/
theorem antisymmetricSummand_not_posDef : ¬ antisymmetricSummand.PosDef := by
  intro h
  have hn : (Pi.single ((0 : Fin 4), (0 : Fin 4)) (1 : ℂ) : Pair → ℂ) ≠ 0 := by simp
  have hq := h.dotProduct_mulVec_pos hn
  rw [antisymmetricSummand_annihilates 0, dotProduct_zero] at hq
  exact lt_irrefl _ hq

/-- Eq. (36). The midpoint is the sum of twice the alternating projector
and the partial transpose of the matrix in Eq. (38). -/
theorem midpoint_decomposition :
    midpointWitness = (2 : ℂ) • pureState alternatingKet + partialTransposeRef antisymmetricSummand := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have hsame : ((k,j) : Pair) = (i,l) ↔ ((i,j) : Pair) = (k,l) := by
    simp [Prod.mk.injEq, eq_comm (a := k) (b := i)]
  have hswap : ((k,j) : Pair) = ((i,l) : Pair).swap ↔ i = j ∧ k = l := by
    simp [Prod.mk.injEq, and_comm, eq_comm (a := j) (b := i)]
  simp only [midpointWitness, Matrix.add_apply, Matrix.smul_apply, pureState, Matrix.vecMulVec_apply,
    partialTransposeRef_apply, antisymmetricSummand_apply, hsame, hswap, Pi.star_apply, smul_eq_mul]
  by_cases hij : i = j
  · by_cases hkl : k = l
    · subst j l
      fin_cases i <;> fin_cases k <;> norm_num [alternatingKet, pairWeight]
    · have hdiff : ¬ (j = k ∧ j = l) := fun h => hkl (h.1.symm.trans h.2)
      simp [alternatingKet, hdiff, hij, hkl]
  · by_cases hdiff : ((i,j) : Pair) = (k,l)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hdiff
      simp [alternatingKet, hij]
    · have hn : ¬ (i = k ∧ j = l) := fun h => hdiff (Prod.ext h.1 h.2)
      simp [alternatingKet, hij, hn]

end QatlibQuantumEntanglement.Papers.BellDiag21
