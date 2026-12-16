module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import QatlibQuantumEntanglement.Papers.PPTCompose26.Composition.SpecialFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Purity and two local depolarizing operations

Jiráková, Černoch, Barasiński and Lemr, arXiv:2312.04957v1, §II Eqs. (2)–(3).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CollPurity23

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped Kronecker

abbrev TwoQubit := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The mixed state in the two-copy experiment's two-qubit spaces. -/
noncomputable def white : TwoQubit := (1 / 4 : ℂ) • 1

/-- Equation (2), parameterized by the source's noise probability. -/
noncomputable def noisyBell (p : ℝ) : TwoQubit :=
  ((1 - p : ℝ) : ℂ) • maximallyEntangledProjector + (p : ℂ) • white

/-- The exact purity feature along the source's white-noise family. -/
theorem noisyBell_trace_square (p : ℝ) :
    (noisyBell p * noisyBell p).trace = ((1 - 3 * p / 2 + 3 * p ^ 2 / 4 : ℝ) : ℂ) := by
  simp only [noisyBell, white, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, maximallyEntangledProjector_mul_self, Matrix.trace_add,
    Matrix.trace_smul, maximallyEntangledProjector_trace, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, Nat.reduceMul, smul_smul, smul_eq_mul]
  norm_num
  ring

/-- Local depolarization on the second subsystem of a two-qubit operator. -/
noncomputable def depolarizeRight (p : ℝ) (X : TwoQubit) : TwoQubit :=
  ((1 - p : ℝ) : ℂ) • X + (p : ℂ) •
    (partialTraceSys X ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))

/-- Depolarization on the first subsystem, via exchange of the factors. -/
noncomputable def depolarizeLeft (p : ℝ) (X : TwoQubit) : TwoQubit :=
  (depolarizeRight p (X.submatrix Prod.swap Prod.swap)).submatrix Prod.swap Prod.swap

private theorem depolarizeRight_noisyBell (p q : ℝ) :
    depolarizeRight p (noisyBell q) = noisyBell (p + q - p * q) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [depolarizeRight, noisyBell, white, partialTraceSys, block, Matrix.trace,
      Fin.sum_univ_two, maximallyEntangledProjector, pureState, Matrix.vecMulVec_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.card_fin, Prod.mk.injEq] <;>
    ring

private theorem noisyBell_swap (p : ℝ) :
    (noisyBell p).submatrix Prod.swap Prod.swap = noisyBell p := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [noisyBell, white, maximallyEntangledProjector, pureState, Matrix.vecMulVec_apply,
      Prod.mk.injEq]

private theorem noisyBell_zero : noisyBell 0 = maximallyEntangledProjector := by simp [noisyBell]

/-- Equation (3). Two independent local depolarizing operations of
probability p give visibility (1−p)² and noise weight (2−p)p. -/
theorem depolarizing_bell_two_sides (p : ℝ) :
    depolarizeLeft p (depolarizeRight p maximallyEntangledProjector) = noisyBell ((2 - p) * p) := by
  rw [← noisyBell_zero, depolarizeRight_noisyBell, depolarizeLeft, noisyBell_swap,
    depolarizeRight_noisyBell, noisyBell_swap]
  congr 1
  ring

/-- The effective operator in Eq. (3) in visibility coordinates. -/
theorem depolarizing_bell_two_sides_visibility (p : ℝ) :
    depolarizeLeft p (depolarizeRight p maximallyEntangledProjector) =
      (((1 - p) ^ 2 : ℝ) : ℂ) • maximallyEntangledProjector +
        ((((2 - p) * p : ℝ) : ℂ)) • white := by
  rw [depolarizing_bell_two_sides, noisyBell, show 1 - (2 - p) * p = (1 - p) ^ 2 by ring]

end QatlibQuantumEntanglement.Papers.CollPurity23
