module

public import QatlibQuantumEntanglement.Papers.TensorWit14.Detection
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity on separable inputs after tensor extension

Theorem 1 of [RutkowskiHorodecki2014] uses positivity on the enlarged
bipartition. Each term of a Gram decomposition of the ancillary factors
acts by a pair of local contractions on the input.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TensorWit14

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker MatrixOrder

variable {α ι κ β : Type*} [DecidableEq ι] [DecidableEq κ]

private def leftContract (u : α → ℂ) : Matrix ι (α × ι) ℂ :=
  Matrix.of fun i p => if i = p.2 then u p.1 else 0

private def rightContract (v : β → ℂ) : Matrix κ (κ × β) ℂ :=
  Matrix.of fun i p => if i = p.1 then v p.2 else 0

private theorem contraction_apply (u : α → ℂ) (v : β → ℂ)
    (p : ι × κ) (q : (α × ι) × (κ × β)) :
    (leftContract u ⊗ₖ rightContract v) p q =
      if p = (q.1.2, q.2.1) then u q.1.1 * v q.2.2 else 0 := by
  by_cases hl : p.1 = q.1.2 <;> by_cases hr : p.2 = q.2.1 <;>
    simp [leftContract, rightContract, Prod.ext_iff, hl, hr]

variable [Fintype ι] [Fintype κ]

private theorem contraction_conjugate_apply (u : α → ℂ) (v : β → ℂ)
    (W : Matrix (ι × κ) (ι × κ) ℂ) (p q : (α × ι) × (κ × β)) :
    (((leftContract u ⊗ₖ rightContract v).conjTranspose * W *
      (leftContract u ⊗ₖ rightContract v)) :
        Matrix ((α × ι) × (κ × β)) ((α × ι) × (κ × β)) ℂ) p q =
      star (u p.1.1 * v p.2.2) * W (p.1.2, p.2.1) (q.1.2, q.2.1) *
        (u q.1.1 * v q.2.2) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (q.1.2, q.2.1)]
  · simp only [contraction_apply, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_eq_single (p.1.2, p.2.1)]
    · rw [Matrix.conjTranspose_apply, contraction_apply]
      simp
    · intro k hk
      rw [Matrix.conjTranspose_apply, contraction_apply]
      simp [hk]
  · intro k hk
    rw [contraction_apply]
    simp [hk]

variable [Fintype α] [Fintype β]

private theorem extend_gram (R : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ)
    (S : Matrix β β ℂ) :
    extend (R.conjTranspose * R) W (S.conjTranspose * S) =
      ∑ i, ∑ j, (leftContract (R i) ⊗ₖ rightContract (S j)).conjTranspose * W *
        (leftContract (R i) ⊗ₖ rightContract (S j)) := by
  ext1 p q
  simp only [extend, Matrix.of_apply, Matrix.sum_apply]
  simp_rw [contraction_conjugate_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_mul]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

omit [DecidableEq ι] [DecidableEq κ] in
private theorem trace_contraction_product (L : Matrix ι (α × ι) ℂ)
    (R : Matrix κ (κ × β) ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ)
    (X : Matrix (α × ι) (α × ι) ℂ) (Y : Matrix (κ × β) (κ × β) ℂ) :
    (((L ⊗ₖ R).conjTranspose * W * (L ⊗ₖ R)) * (X ⊗ₖ Y)).trace =
      (W * ((L * X * L.conjTranspose) ⊗ₖ (R * Y * R.conjTranspose))).trace := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (L ⊗ₖ R).conjTranspose]
  simp only [Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- The tensor extension has nonnegative expectation on every separable
operator across the enlarged split if the original pairing is nonnegative
on all positive product operators. The ancillary operators may be singular. -/
theorem extend_nonneg_of_separable [DecidableEq α] [DecidableEq β]
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hW : ∀ (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ),
      X.PosSemidef → Y.PosSemidef → 0 ≤ (W * (X ⊗ₖ Y)).trace.re)
    (ρ : Matrix ((α × ι) × (κ × β)) ((α × ι) × (κ × β)) ℂ)
    (hρ : IsSeparable ρ) :
    0 ≤ (extend P W Q * ρ).trace.re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hρ
  change 0 ≤ (extend (R.conjTranspose * R) W (S.conjTranspose * S) *
    (∑ i : Fin n, A i ⊗ₖ B i)).trace.re
  rw [extend_gram]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => ?_
  refine Finset.sum_nonneg fun j _ => ?_
  rw [trace_contraction_product]
  exact hW _ _ ((hA k).mul_mul_conjTranspose_same _) ((hB k).mul_mul_conjTranspose_same _)

/-- A Hermitian operator that is nonnegative on the separable cone and has
negative expectation on some density operator. -/
structure IsWitness {a b : Type*} [Fintype a] [Fintype b]
    (W : Matrix (a × b) (a × b) ℂ) : Prop where
  hermitian : W.IsHermitian
  nonneg_on_separable : ∀ ρ, IsSeparable ρ → 0 ≤ (W * ρ).trace.re
  detects : ∃ ρ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (W * ρ).trace.re < 0

private theorem exists_ancillary_state {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    (P : Matrix a a ℂ) (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    ∃ (S : Matrix a a ℂ) (c : ℝ), S.PosSemidef ∧ S.trace = 1 ∧
      0 < c ∧ (P * S).trace = (c : ℂ) := by
  have hnonneg := Complex.nonneg_iff.mp hP.trace_nonneg
  have hreal : P.trace = (P.trace.re : ℂ) := Complex.ext rfl hnonneg.2.symm
  have hpos : 0 < P.trace.re := lt_of_le_of_ne hnonneg.1 fun h => hP0 (hP.trace_eq_zero_iff.mp
    (by rw [hreal, ← h, Complex.ofReal_zero]))
  let d : ℝ := Fintype.card a
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos (α := a)
  let S : Matrix a a ℂ := ((d⁻¹ : ℝ) : ℂ) • 1
  refine ⟨S, d⁻¹ * P.trace.re, Matrix.PosSemidef.one.smul ?_, ?_,
    mul_pos (inv_pos.mpr hd) hpos, ?_⟩
  · exact_mod_cast inv_nonneg.mpr hd.le
  · rw [show S = ((d⁻¹ : ℝ) : ℂ) • 1 from rfl, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    change ((d⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
  · rw [show S = ((d⁻¹ : ℝ) : ℂ) • 1 from rfl, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, hreal, Complex.ofReal_mul]
    simp

/-- Theorem 1 with each ancillary operator assumed nonzero. The extended
witness detects an input formed from the original detected density operator
and maximally mixed ancillary states. -/
theorem extend_isWitness [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hW : IsWitness W) :
    IsWitness (extend P W Q) := by
  refine ⟨extend_isHermitian P W Q hP.isHermitian hW.hermitian hQ.isHermitian, ?_, ?_⟩
  · intro ρ hρ
    exact extend_nonneg_of_separable P W Q hP hQ
      (fun X Y hX hY => hW.nonneg_on_separable _ (IsSeparable.kronecker hX hY)) ρ hρ
  · obtain ⟨ρ, hρ, htrace, hdetect⟩ := hW.detects
    obtain ⟨S, a, hS, hStrace, ha, hPairA⟩ := exists_ancillary_state P hP hP0
    obtain ⟨T, b, hT, hTtrace, hb, hPairB⟩ := exists_ancillary_state Q hQ hQ0
    refine ⟨extend S ρ T, extend_posSemidef S ρ T hS hρ hT, ?_,
      extend_detects P S W ρ Q T hPairA hPairB ha hb hdetect⟩
    rw [trace_extend, hStrace, htrace, hTtrace, one_mul, one_mul]

end QatlibQuantumEntanglement.Papers.TensorWit14
