module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-qubit X-state CHSH parameters

Zhang and Wang, arXiv:2005.03835v2, Eqs. (2), (9), and (10).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NessBell20

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open QatlibQuantumEntanglement.Papers.FullBloch25
open scoped Kronecker

/-- A real-coherence X-state in the source's basis. -/
def density (a b c d u v : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  xState (Equiv.swap 0 1) ![a,b] ![d,c] ![(u : ℂ),(v : ℂ)]

/-- Trace against two Cartesian qubit measurements. -/
noncomputable def correlation (a b c d u v : ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  (density a b c d u v * (observable x ⊗ₖ observable y)).trace.re

/-- The real-coherence X-state has the three diagonal correlation values
(2(u+v),2(v-u),a+d-b-c). -/
theorem correlation_eq (a b c d u v : ℝ) (x y : Fin 3 → ℝ) :
    correlation a b c d u v x y =
      2 * (u + v) * x 0 * y 0 + 2 * (v - u) * x 1 * y 1 + (a + d - b - c) * x 2 * y 2 := by
  norm_num [correlation, density, xState, pairedLabel, pairBlock, Matrix.blockDiagonal_apply,
    Matrix.submatrix_apply, Equiv.swap_apply_def, observable, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.star_def]
  ring

/-- The candidate CHSH energy in Eq. (10) for nonnegative coherences,
after absorbing their phases in local basis orientations. -/
noncomputable def energy (a b c d u v : ℝ) : ℝ :=
  max (8 * (u ^ 2 + v ^ 2)) ((a + d - b - c) ^ 2 + 4 * (u + v) ^ 2)

/-- The maximum pair sum of squared Cartesian correlations reduces to
the two terms displayed in Eq. (10) in the nonnegative real-coherence model. -/
theorem energy_eq_pair_max (a b c d u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let x := 2 * (u + v)
    let y := 2 * (v - u)
    let z := a + d - b - c
    max (x ^ 2 + y ^ 2) (max (x ^ 2 + z ^ 2) (y ^ 2 + z ^ 2)) =
      energy a b c d u v := by
  dsimp only
  have hxy : (2 * (v - u)) ^ 2 ≤ (2 * (u + v)) ^ 2 := by
    nlinarith [mul_nonneg hu hv]
  rw [max_eq_left (add_le_add_left hxy _)]
  unfold energy
  congr 1 <;> ring

/-- The source's candidate score exceeds two exactly when its energy
exceeds one. -/
theorem visibility_iff (a b c d u v : ℝ) :
    2 < 2 * Real.sqrt (energy a b c d u v) ↔ 1 < energy a b c d u v := by
  have h : 2 < 2 * Real.sqrt (energy a b c d u v) ↔
      1 < Real.sqrt (energy a b c d u v) := by constructor <;> intro h <;> linarith
  rw [h, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

end QatlibQuantumEntanglement.Papers.NessBell20
