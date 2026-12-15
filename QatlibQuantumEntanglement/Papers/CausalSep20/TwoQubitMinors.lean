module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# Two principal minors of a two-qubit partial transpose

Equations (2)–(3) of arXiv:2012.09428v2 specify the two principal minors.
PPT implies the two inequalities. An exact pure state shows that the two
inequalities alone do not imply PPT for an arbitrary two-qubit state.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CausalSep20

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder

/-- The two complementary basis pairs in Eqs. (2)–(3). -/
def complementaryPair (j : Fin 2) (i : Fin 2) : Fin 2 × Fin 2 :=
  (i, if j = 0 then i else 1 - i)

/-- The determinant of the selected partial-transpose principal submatrix. -/
noncomputable def pptMinor (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (j : Fin 2) : ℂ :=
  ((partialTransposeRef ρ).submatrix (complementaryPair j) (complementaryPair j)).det

/-- PPT implies the nonnegativity of both proposed determinants. -/
theorem pptMinor_nonneg {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hppt : (partialTransposeRef ρ).PosSemidef) (j : Fin 2) : 0 ≤ pptMinor ρ j :=
  (hppt.submatrix (complementaryPair j)).det_nonneg

/-- The two-qubit ket with amplitudes `(1, 1, 1, -1)/2` in basis order
`00, 01, 10, 11`. -/
noncomputable def rotatedBellKet (p : Fin 2 × Fin 2) : ℂ :=
  if p = (1, 1) then -1 / 2 else 1 / 2

private noncomputable def negativeKet (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 0) then -1 else 1

/-- Both minors are zero for the normalized pure rotated Bell state, yet
its partial transpose has a strictly negative quadratic form. -/
theorem rotatedBell_two_minors_zero_not_ppt :
    let ρ := outerProduct rotatedBellKet
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ (∀ j, pptMinor ρ j = 0) ∧ ¬ (partialTransposeRef ρ).PosSemidef := by
  dsimp only
  refine ⟨outerProduct_posSemidef _, ?_, ?_, ?_⟩
  · norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      outerProduct_apply, rotatedBellKet, map_ofNat]
  · intro j
    fin_cases j <;>
      norm_num [pptMinor, Matrix.det_fin_two, complementaryPair, partialTransposeRef_apply,
        outerProduct_apply, rotatedBellKet]
  · intro hppt
    have hq := hppt.dotProduct_mulVec_nonneg negativeKet
    norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, negativeKet,
      partialTransposeRef_apply, outerProduct_apply, rotatedBellKet, Complex.le_def] at hq

end QatlibQuantumEntanglement.Papers.CausalSep20
