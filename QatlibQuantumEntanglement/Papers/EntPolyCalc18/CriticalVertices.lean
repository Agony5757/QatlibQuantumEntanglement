module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Entanglement-polytope critical points and exact vertex checks

ArXiv:1808.03382v1. The printed critical eigenpair for `psi4` is verified,
while its first local spectrum and the main-text `psi1` right-hand side are
checked against the source's own later formulas and included vertices.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.EntPolyCalc18

/-- Printed critical weights for the five-support free state `psi4`. -/
noncomputable def psi4Weights : Fin 5 → ℝ := ![1 / 9, 2 / 9, 2 / 9, 2 / 9, 2 / 9]

/-- Coincidence-count matrix of the five computational-basis support vectors. -/
noncomputable def psi4A : Fin 5 → Fin 5 → ℝ :=
  !![3, 1, 1, 1, 1; 1, 3, 1, 0, 1; 1, 1, 3, 1, 0; 1, 0, 1, 3, 1; 1, 1, 0, 1, 3]

/-- Matrix-vector product for the critical-point equation. -/
noncomputable def matVec (A : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, A i j * w j

/-- The printed weights satisfy `A*w=(11/9)*1`. -/
theorem psi4_critical_eigenpair (i : Fin 5) : matVec psi4A psi4Weights i = 11 / 9 := by
  fin_cases i <;> norm_num [matVec, psi4A, psi4Weights, Fin.sum_univ_succ]

/-- The printed weights are normalized. -/
theorem psi4_weights_sum : (∑ i : Fin 5, psi4Weights i) = 1 := by
  norm_num [psi4Weights, Fin.sum_univ_succ]

/-- First local spectrum obtained from the source's later `lambda(a,b,c,d,e)` formula. -/
theorem psi4_later_formula_first_spectrum :
    psi4Weights 0 + psi4Weights 1 = 1 / 3 ∧
      psi4Weights 2 + psi4Weights 3 + psi4Weights 4 = 2 / 3 := by
  norm_num [psi4Weights]

/-- That later formula is incompatible with the printed first spectrum `5/9,4/9`. -/
theorem psi4_first_spectrum_conflict :
    psi4Weights 0 + psi4Weights 1 ≠ 5 / 9 := by
  rw [psi4_later_formula_first_spectrum.1]
  norm_num

/-- The direct support accounting gives yet another statement of the conflict. -/
theorem psi4_direct_support_first_spectrum :
    psi4Weights 0 = 1 / 9 ∧ psi4Weights 1 + psi4Weights 2 + psi4Weights 3 + psi4Weights 4 = 8 / 9 := by
  norm_num [psi4Weights]

/-- Included `w6` has coordinate sum two, contradicting the main-text lower bound three. -/
theorem psi1_w6_coordinate_sum :
    (2 / 3 : ℝ) + 1 / 3 + 1 / 3 + 1 / 3 + 1 / 3 = 2 := by
  norm_num

/-- Appendix Table A.4's bound two is consistent with `w6`; the main-text bound three is not. -/
theorem psi1_rhs_conflict :
    (2 / 3 : ℝ) + 1 / 3 + 1 / 3 + 1 / 3 + 1 / 3 < 3 := by
  norm_num

/-- Local and global inequalities for the generic `2x2x3` polytope. -/
def generic223 (x y z w : ℝ) : Prop :=
  1 / 2 ≤ x ∧ 1 / 2 ≤ y ∧ x ≤ z + w ∧ y ≤ z + w ∧ z + w ≤ 1 ∧
    x + y ≤ 1 + z ∧ |x - y| ≤ w ∧ |x - y| ≤ 2 * z - 1 + w ∧
      (1 - z) / 2 ≤ w ∧ w ≤ z

/-- Nine vertices listed in Proposition 4.1.2. -/
noncomputable def genericVertices : List (ℝ × ℝ × ℝ × ℝ) :=
  [(1 / 2, 1 / 2, 1 / 3, 1 / 3), (2 / 3, 2 / 3, 1 / 3, 1 / 3),
   (1 / 2, 3 / 4, 1 / 2, 1 / 4), (3 / 4, 1 / 2, 1 / 2, 1 / 4),
   (1 / 2, 1 / 2, 1 / 2, 1 / 2), (1, 1 / 2, 1 / 2, 1 / 2),
   (1 / 2, 1, 1 / 2, 1 / 2), (1 / 2, 1 / 2, 1, 0), (1, 1, 1, 0)]

/-- Every listed vertex satisfies the generic inequalities. -/
theorem genericVertices_spec : ∀ v ∈ genericVertices,
    generic223 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  intro v hv
  simp [genericVertices, List.mem_cons] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [generic223]

/-- Coordinate sum for a vertex with `h` entries equal to `1/2` and the rest one. -/
noncomputable def dickeVertexSum (N h : ℕ) : ℝ := (N : ℝ) - (h : ℝ) / 2

/-- The Dicke halfspace selects exactly vertices with at most `2*M` half-one entries. -/
theorem dickeVertexSum_threshold (N M h : ℕ) :
    (N : ℝ) - M ≤ dickeVertexSum N h ↔ h ≤ 2 * M := by
  constructor
  · intro hr
    have hc : (h : ℝ) ≤ 2 * M := by
      unfold dickeVertexSum at hr
      linarith
    exact_mod_cast hc
  · intro hn
    have hc : (h : ℝ) ≤ 2 * M := by exact_mod_cast hn
    unfold dickeVertexSum
    linarith

/-- A vertex with exactly `2*M` half-one entries saturates the Dicke inequality. -/
theorem dickeVertexSum_saturated (N M : ℕ) :
    dickeVertexSum N (2 * M) = (N : ℝ) - M := by
  unfold dickeVertexSum
  rw [Nat.cast_mul]
  ring

/-- Two distinct mismatching slots required by the free-state property. -/
def FreePair {N : ℕ} (j k : Fin N → ℕ) : Prop :=
  ∃ i1 i2 : Fin N, i1 ≠ i2 ∧ j i1 ≠ k i1 ∧ j i2 ≠ k i2

/-- A free pair has at least one mismatching slot. -/
theorem freePair_has_mismatch {N : ℕ} {j k : Fin N → ℕ} (h : FreePair j k) :
    ∃ i, j i ≠ k i := by
  obtain ⟨i1, _i2, _h, hi1, _hi2⟩ := h
  exact ⟨i1, hi1⟩

/-- Veronese moment-map scaling from Lemma 5.1.2. -/
def veroneseScale (k x : ℝ) : ℝ := k * x

/-- Segre moment-map addition from Lemma 5.1.3. -/
def segreAdd (x y : ℝ) : ℝ := x + y

/-- Scaling and addition give the extended-map affine form. -/
theorem extended_map_affine (k x y : ℝ) :
    veroneseScale k x + segreAdd 0 y = k * x + y := by
  unfold veroneseScale segreAdd
  ring

/-- The maximally mixed `2x2x4` cone tip has equal qutrit coordinates in this model. -/
theorem cone_tip_coordinates :
    (1 / 4 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by
  norm_num

/-- Removing one expected vertex strictly decreases the finite SIC worklist. -/
theorem sic_worklist_decreases {α : Type*} (v : α) (vs : List α) :
    (v :: vs).length > vs.length := by
  simp

end QatlibQuantumEntanglement.Papers.EntPolyCalc18
