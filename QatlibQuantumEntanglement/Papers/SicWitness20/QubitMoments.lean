module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Moments of the tetrahedral qubit SIC probabilities

Li, Lai, Liang, Fei and Wang, arXiv:2011.01705v1,
Eq. (1) and the centered probabilities used in Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SicWitness20

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

/-- The four signed Pauli coordinates of a tetrahedron. -/
def tetra (u v : Bool) (j : Fin 3) : ℝ :=
  if j = 0 then (if u then -1 else 1)
  else if j = 1 then (if v then -1 else 1)
  else if u == v then 1 else -1

/-- Qubit SIC outcome probability in Bloch coordinates, with the
tetrahedron sign and one factor of 1/√3. -/
noncomputable def sicProbability (r : Fin 3 → ℝ) (u v : Bool) : ℝ :=
  (1 + (Real.sqrt 3)⁻¹ * ∑ j, tetra u v j * r j) / 4

/-- The qubit second-moment formula used in Eq. (1), including the
mixed-state purity dependence. -/
theorem sic_second_moment (r : Fin 3 → ℝ) :
    (∑ u : Bool, ∑ v : Bool, sicProbability r u v ^ 2) =
      1 / 4 + (∑ j, r j ^ 2) / 12 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp [sicProbability, tetra, Fin.sum_univ_succ]
  field_simp [hne]
  nlinarith only [hs]

/-- The centered qubit second moment is bounded by 1/12 for Bloch
vectors in the unit ball, with equality on the unit sphere. -/
theorem sic_centered_second_moment_le (r : Fin 3 → ℝ)
    (hr : (∑ j, r j ^ 2) ≤ 1) :
    (∑ u : Bool, ∑ v : Bool, (sicProbability r u v - 1 / 4) ^ 2) ≤ 1 / 12 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have h : (∑ u : Bool, ∑ v : Bool, (sicProbability r u v - 1 / 4) ^ 2) =
      (∑ j, r j ^ 2) / 12 := by
    simp [sicProbability, tetra, Fin.sum_univ_succ]
    field_simp [hne]
    nlinarith only [hs]
  rw [h]
  linarith

end QatlibQuantumEntanglement.Papers.SicWitness20
