module

public import QatlibQuantumEntanglement.Papers.PhBell07.SchmidtExpectation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The generalized Werner family from Eq. (9)

The Peres–Horodecki threshold follows from the antidiagonal block
receiving the partially transposed coherence.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhBell07

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped ComplexOrder

/-- The generalized Werner operator, with source weight p and real
Schmidt amplitudes s and c. -/
noncomputable def generalizedWerner (p s c : ℝ) : Matrix TwoQubit TwoQubit ℂ :=
  (p : ℂ) • pureState (schmidtKet s c) + (↑((1 - p) / 4) : ℂ) • 1

private def flipSecond : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private theorem flipSecond_involutive : Function.Involutive flipSecond := by
  intro i
  exact Equiv.swap_apply_self _ _ _

private theorem werner_eq_xState (p s c : ℝ) :
    generalizedWerner p s c =
      xState flipSecond (fun b => (1 - p) / 4 + if b = 0 then p * s ^ 2 else 0)
        (fun b => (1 - p) / 4 + if b = 0 then p * c ^ 2 else 0)
        (fun b => if b = 0 then (↑(p * s * c) : ℂ) else 0) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [generalizedWerner, pureState, Matrix.vecMulVec_apply, schmidtKet, xState, pairedLabel,
      pairBlock, flipSecond, Matrix.blockDiagonal_apply, Matrix.one_apply, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_add] <;> ring

/-- Eq. (9). For the physical mixing interval the PPT test is the exact
comparison between transferred coherence and the mixed-state diagonal. -/
theorem generalizedWerner_ppt_iff {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (s c : ℝ) :
    (partialTransposeRef (generalizedWerner p s c)).PosSemidef ↔
      (1 + 4 * |s * c|) * p ≤ 1 := by
  rw [werner_eq_xState, partialTranspose_xState _ flipSecond_involutive, xState_posSemidef_iff]
  have hbase : 0 ≤ (1 - p) / 4 := by linarith
  have h0 : flipSecond 0 = 1 := Equiv.swap_apply_left _ _
  have h1 : flipSecond 1 = 0 := Equiv.swap_apply_right _ _
  have hblock : Complex.normSq (star (↑(p * s * c) : ℂ)) ≤ ((1 - p) / 4) * ((1 - p) / 4) ↔
      (1 + 4 * |s * c|) * p ≤ 1 := by
    rw [Complex.star_def, Complex.conj_ofReal, Complex.normSq_ofReal,
      ← pow_two (p * s * c), ← pow_two ((1 - p) / 4), ← sq_abs (p * s * c)]
    rw [sq_le_sq₀ (abs_nonneg _) hbase]
    rw [mul_assoc, abs_mul, abs_of_nonneg hp]
    constructor <;> intro hh <;> nlinarith
  constructor
  · intro h
    exact hblock.mp (by simpa [h1] using (h 1).2.2)
  · intro h b
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases hb with rfl | rfl
    · have hs : 0 ≤ (1 - p) / 4 + p * s ^ 2 := add_nonneg hbase (mul_nonneg hp (sq_nonneg s))
      have hc : 0 ≤ (1 - p) / 4 + p * c ^ 2 := add_nonneg hbase (mul_nonneg hp (sq_nonneg c))
      simpa [h0, hs, hc] using mul_nonneg hs hc
    · simpa [h1, hbase] using hblock.mpr h

end QatlibQuantumEntanglement.Papers.PhBell07
