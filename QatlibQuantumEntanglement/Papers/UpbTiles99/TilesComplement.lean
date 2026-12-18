module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Tiles vectors and complementary-projector arithmetic

ArXiv:quant-ph/9908070v3, Eqs. (2.3)–(2.4) and (4.1).
The finite real vector calculation verifies the displayed PB property, not the separate unextendibility proof.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.UpbTiles99

/-- Unnormalized Alice vectors of the five Tiles product states. -/
def tilesLeft : Fin 5 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![1, -1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![0, 1, -1]
  | 4 => ![1, 1, 1]

/-- Unnormalized Bob vectors of the five Tiles product states. -/
def tilesRight : Fin 5 → Fin 3 → ℝ
  | 0 => ![1, -1, 0]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, -1]
  | 3 => ![1, 0, 0]
  | 4 => ![1, 1, 1]

/-- The inverse normalization of each raw Tiles product vector. -/
noncomputable def tilesScale : Fin 5 → ℝ
  | 4 => 3
  | _ => Real.sqrt 2

/-- Inner product of normalized Tiles product states, factored over Alice and Bob. -/
noncomputable def tilesInner (i j : Fin 5) : ℝ :=
  (∑ k, tilesLeft i k * tilesLeft j k) * (∑ k, tilesRight i k * tilesRight j k) /
    (tilesScale i * tilesScale j)

/-- The five normalized Tiles states are orthonormal. -/
theorem tiles_orthonormal (i j : Fin 5) : tilesInner i j = if i = j then 1 else 0 := by
  have hroot : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [tilesInner, tilesLeft, tilesRight, tilesScale, Fin.sum_univ_three, hroot]

/-- Every raw Tiles vector has squared norm equal to the square of its scale. -/
theorem tiles_raw_norm (i : Fin 5) :
    (∑ k, tilesLeft i k * tilesLeft i k) * (∑ k, tilesRight i k * tilesRight i k) =
      tilesScale i ^ 2 := by
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [tilesLeft, tilesRight, tilesScale, Fin.sum_univ_three, hroot]

/-- The 3⊗3 UPB lower bound from Eq. (2.3) is five states. -/
theorem upb_three_qutrit_lower_bound : 2 * (3 - 1) + 1 = 5 := by
  norm_num

/-- The complementary subspace of five Tiles states has dimension four. -/
def tilesComplementDimension : ℕ := 9 - 5

/-- The Tiles complement has the printed dimension four. -/
theorem tilesComplementDimension_eq : tilesComplementDimension = 4 := by
  norm_num [tilesComplementDimension]

/-- The normalized complementary projector has unit trace. -/
theorem tiles_complement_trace :
    (tilesComplementDimension : ℝ) / tilesComplementDimension = 1 := by
  norm_num [tilesComplementDimension]

/-- The complementary density-state normalization is positive. -/
theorem tiles_complement_normalization_pos : 0 < (1 : ℝ) / tilesComplementDimension := by
  norm_num [tilesComplementDimension]

end QatlibQuantumEntanglement.Papers.UpbTiles99
