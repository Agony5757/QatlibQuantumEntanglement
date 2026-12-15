module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import QuantumInfo.ForMathlib.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# GHZ and W marginals and entanglement balance

Ishizaka and Plenio, arXiv:quant-ph/0503025v2, Eqs. (1), (3), (6)
and the entropy-based obstructions in Eqs. (11)–(17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptMregs05

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

/-- The computational coordinates of the three qubits in the A|BC cut. -/
abbrev ThreeQubit := Fin 2 × (Fin 2 × Fin 2)

/-- The two unnormalized GHZ amplitudes in the computational basis. -/
def ghzAmplitude (p : ThreeQubit) : ℂ :=
  if p = (0, (0, 0)) ∨ p = (1, (1, 1)) then 1 else 0

/-- The three unnormalized W amplitudes in the computational basis. -/
def wAmplitude (p : ThreeQubit) : ℂ :=
  if p = (0, (0, 1)) ∨ p = (0, (1, 0)) ∨ p = (1, (0, 0)) then 1 else 0

/-- The trace-one GHZ projector from Eq. (1). -/
noncomputable def ghzState : Matrix ThreeQubit ThreeQubit ℂ :=
  (1 / 2 : ℂ) • pureState ghzAmplitude

/-- The trace-one W projector from Eq. (3). -/
noncomputable def wState : Matrix ThreeQubit ThreeQubit ℂ :=
  (1 / 3 : ℂ) • pureState wAmplitude

/-- The GHZ one-party marginal has the two eigenvalues used in Eq. (6). -/
theorem ghz_traceRight :
    ghzState.traceRight = diagonal ![(1 / 2 : ℂ), 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ghzState, pureState, ghzAmplitude, Matrix.traceRight, Fin.sum_univ_two,
      Fintype.sum_prod_type, Matrix.vecMulVec_apply]

/-- The W one-party marginal has weights 2/3 and 1/3. -/
theorem w_traceRight :
    wState.traceRight = diagonal ![(2 / 3 : ℂ), 1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [wState, pureState, wAmplitude, Matrix.traceRight, Fin.sum_univ_two,
      Fintype.sum_prod_type, Matrix.vecMulVec_apply]

/-- The unnormalized symmetric one-excitation Bell vector. -/
def bellAmplitude (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 1) ∨ p = (1, 0) then 1 else 0

/-- The W two-party marginal used in Eq. (11) is the mixture of the
computational zero projector and the symmetric one-excitation Bell projector. -/
theorem w_traceLeft :
    wState.traceLeft =
      (1 / 3 : ℂ) • pureState (fun p : Fin 2 × Fin 2 => if p = (0, 0) then 1 else 0) +
      (1 / 3 : ℂ) • pureState bellAmplitude := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [wState, pureState, wAmplitude, bellAmplitude, Matrix.traceLeft, Fin.sum_univ_two,
      Matrix.vecMulVec_apply]

/-- Entropy in bits of a diagonal binary marginal. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Entropy of the one-qubit W marginal in Eq. (6). -/
noncomputable def wEntropy : ℝ := binaryEntropy (1 / 3)

/-- The one-qubit GHZ marginal has entropy one bit. -/
theorem ghz_marginal_entropy : binaryEntropy (1 / 2) = 1 := by
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hneg : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold binaryEntropy Real.logb
  norm_num [hlog]

/-- The exact expression for the W marginal entropy in Eq. (6). -/
theorem wEntropy_eq : wEntropy = Real.log 3 / Real.log 2 - 2 / 3 := by
  have hlog₁ : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hlog₂ : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have h₀ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold wEntropy binaryEntropy Real.logb
  rw [show 1 - (1 / 3 : ℝ) = 2 / 3 by norm_num, hlog₁, hlog₂]
  field_simp
  ring

/-- The two strict logarithmic comparisons in Eqs. (6) and (11).
Their integer forms are 3³ < 2⁵ and 2¹⁴ < 3⁹. -/
theorem entropy_comparisons : wEntropy < 1 ∧ 1 < 1 / 9 + wEntropy := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlower : Real.log ((2 : ℝ) ^ 14) < Real.log ((3 : ℝ) ^ 9) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hupper hlower
  norm_num at hupper hlower
  have hhigh : Real.log 3 / Real.log 2 < 5 / 3 := (div_lt_iff₀ htwo).mpr (by linarith)
  have hlow : 14 / 9 < Real.log 3 / Real.log 2 :=
    (lt_div_iff₀ htwo).mpr (by linarith)
  rw [wEntropy_eq]
  constructor <;> linarith

/-- The bipartite and tripartite reversible balance equations are
incompatible for GHZ and W under the lower bound in Eq. (11). -/
theorem ghz_w_balance_impossible
    {nG nW tripartiteW : ℝ} (hnW : 0 < nW) (htrip : 1 / 9 + wEntropy ≤ tripartiteW)
    (hcut : nG = nW * wEntropy) (hjoint : nG = nW * tripartiteW) : False := by
  have hgap : wEntropy < tripartiteW :=
    entropy_comparisons.1.trans (entropy_comparisons.2.trans_le htrip)
  exact (ne_of_lt (mul_lt_mul_of_pos_left hgap hnW)) (hcut.symm.trans hjoint)

/-- The three cut balances and the tripartite lower bound in
Eqs. (13)–(17) for a W/EPR generating set cannot all hold. -/
theorem w_epr_ghz_balance_impossible
    {nG nW nAB nAC nBC twoPartyBound : ℝ}
    (hnW : 0 < nW) (hnAB : 0 ≤ nAB) (hbound : 1 / 9 ≤ twoPartyBound)
    (hA : nG = nW * wEntropy + nAB + nAC)
    (hB : nG = nW * wEntropy + nAB + nBC)
    (hC : nG = nW * wEntropy + nAC + nBC)
    (hABC : nW * (twoPartyBound + wEntropy) + nAB + nAC + nBC ≤ nG) : False := by
  have heq₁ : nAC = nAB := by linarith
  have heq₂ : nBC = nAB := by linarith
  have hp : 0 < nW * twoPartyBound := mul_pos hnW (lt_of_lt_of_le (by norm_num) hbound)
  simp only [heq₁, heq₂, mul_add] at hABC hA
  linarith

end QatlibQuantumEntanglement.Papers.PptMregs05
