module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intensity formulas and the two-excitation second-order-correlation counterexample

ArXiv:1610.09128v1, Eqs. (5)–(23). The intensity expressions and their extrema are reproduced.
On the full eight-dimensional three-qubit state space, the raising operators are defined on every
computational basis vector. For an arbitrary two-excitation state, one application of the total
raising operator leaves only `|111⟩`; every further raising operator annihilates it. Consequently
the numerator of (11), `⟨E⁻E⁻E⁺E⁺⟩`, is zero. The printed numerators of (12), (13) and (23) are
instead `4(I−1)`, identifying the algebraic mismatch.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.DipoleGhzW16

/-- Intensity (6), with `s=1`, and (8), with `s=−1`. -/
noncomputable def lineIntensity (c₁₂ c₂₃ c₁₃ s : ℝ) : ℝ :=
  2 + (1 / 2) * (c₁₃ + s * Real.sqrt 2 * (c₁₂ + c₂₃))

/-- Intensity (10) of the antisymmetric two-excitation GHZ-type state. -/
noncomputable def lineGhzIntensity (c₁₃ : ℝ) : ℝ := 2 - c₁₃

/-- Symmetric loop intensity (18). -/
noncomputable def loopIntensity (c₁₂ c₂₃ c₁₃ : ℝ) : ℝ :=
  2 + (2 / 3) * (c₁₂ + c₂₃ + c₁₃)

/-- Loop GHZ intensity (20) or (22); the selected pair is supplied by its cosine. -/
noncomputable def loopGhzIntensity (c : ℝ) : ℝ := 2 - c

theorem lineIntensity_symmetric (c₁₂ c₂₃ c₁₃ : ℝ) :
    lineIntensity c₁₂ c₂₃ c₁₃ 1 = 2 + (1 / 2) *
      (c₁₃ + Real.sqrt 2 * (c₁₂ + c₂₃)) := by
  unfold lineIntensity
  ring

theorem lineIntensity_antisymmetric (c₁₂ c₂₃ c₁₃ : ℝ) :
    lineIntensity c₁₂ c₂₃ c₁₃ (-1) = 2 + (1 / 2) *
      (c₁₃ - Real.sqrt 2 * (c₁₂ + c₂₃)) := by
  unfold lineIntensity
  ring

/-- The symmetric maximum is `5/2+√2`, printed as 3.914. -/
theorem line_symmetric_maximum : lineIntensity 1 1 1 1 = 5 / 2 + Real.sqrt 2 := by
  unfold lineIntensity
  ring

/-- The antisymmetric minimum is `5/2−√2`, printed as 1.086. -/
theorem line_antisymmetric_minimum : lineIntensity 1 1 1 (-1) = 5 / 2 - Real.sqrt 2 := by
  unfold lineIntensity
  ring

theorem line_extrema_printed_values :
    39135 / 10000 < lineIntensity 1 1 1 1 ∧ lineIntensity 1 1 1 1 < 39145 / 10000 ∧
      10855 / 10000 < lineIntensity 1 1 1 (-1) ∧ lineIntensity 1 1 1 (-1) < 10865 / 10000 := by
  rw [line_symmetric_maximum, line_antisymmetric_minimum]
  have hlo : (141421 : ℝ) / 100000 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 2 < (141422 : ℝ) / 100000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Printed numerator of (12) or (13), with the sign `s` selecting the two states. -/
noncomputable def printedLineNumerator (c₁₂ c₂₃ c₁₃ s : ℝ) : ℝ :=
  4 + 2 * (c₁₃ + s * Real.sqrt 2 * (c₁₂ + c₂₃))

/-- Printed numerator of (23) for the symmetric loop state. -/
noncomputable def printedLoopNumerator (c₁₂ c₂₃ c₁₃ : ℝ) : ℝ :=
  4 + (8 / 3) * (c₁₂ + c₂₃ + c₁₃)

/-- The printed line numerator equals `4(I−1)`, not the vanishing two-excitation numerator. -/
theorem printedLineNumerator_eq (c₁₂ c₂₃ c₁₃ s : ℝ) :
    printedLineNumerator c₁₂ c₂₃ c₁₃ s = 4 * (lineIntensity c₁₂ c₂₃ c₁₃ s - 1) := by
  unfold printedLineNumerator lineIntensity
  ring

/-- The same identification holds for the loop expression (23). -/
theorem printedLoopNumerator_eq (c₁₂ c₂₃ c₁₃ : ℝ) :
    printedLoopNumerator c₁₂ c₂₃ c₁₃ = 4 * (loopIntensity c₁₂ c₂₃ c₁₃ - 1) := by
  unfold printedLoopNumerator loopIntensity
  ring

/-- The computational basis of three qubits. -/
abbrev Basis := Fin 3 → Fin 2
abbrev State := Basis → ℂ

/-- An arbitrary two-excitation state: `c 0,c 1,c 2` multiply `|011⟩,|101⟩,|110⟩`. -/
def twoExcitationState (c : Fin 3 → ℂ) : State := fun b =>
  if b = ![0, 1, 1] then c 0 else if b = ![1, 0, 1] then c 1
    else if b = ![1, 1, 0] then c 2 else 0

/-- The physical raising operator on atom `j`, defined on all eight basis vectors. -/
def raise (j : Fin 3) (ψ : State) : State := fun b =>
  if b j = 1 then ψ (Function.update b j 0) else 0

/-- One application of `E⁺ = Σⱼ phaseⱼ Sⱼ⁺` to a two-excitation state. -/
noncomputable def ePlusOnce (phase c : Fin 3 → ℂ) : State :=
  ∑ j : Fin 3, phase j • raise j (twoExcitationState c)

/-- Exact first application: only `|111⟩` survives, with the coherent sum of amplitudes. -/
theorem ePlusOnce_eq (phase c : Fin 3 → ℂ) :
    ePlusOnce phase c = fun b => if b = ![1, 1, 1]
      then phase 0 * c 0 + phase 1 * c 1 + phase 2 * c 2 else 0 := by
  funext b
  let x := b 0
  let y := b 1
  let z := b 2
  have hb : b = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  rw [hb]
  clear hb
  clear_value x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    norm_num [ePlusOnce, raise, twoExcitationState, Fin.sum_univ_three, Function.update_eq_iff, Fin.forall_fin_succ]

/-- Every further raising operator annihilates the one-excitation remainder `|111⟩`. -/
theorem raise_ePlusOnce (j : Fin 3) (phase c : Fin 3 → ℂ) : raise j (ePlusOnce phase c) = 0 := by
  rw [ePlusOnce_eq]
  funext b
  by_cases hb : b j = 1
  · have hne : Function.update b j 0 ≠ ![1, 1, 1] := by
      intro h
      have hj := congrFun h j
      simp only [Function.update_self] at hj
      fin_cases j <;> norm_num at hj
    simp [raise, hb, hne]
  · simp [raise, hb]

/-- The normally ordered numerator in (11) is zero for every two-excitation state and phases. -/
theorem ePlus_ePlus_twoExcitation (j : Fin 3) (phase c : Fin 3 → ℂ) :
    raise j (ePlusOnce phase c) = 0 := raise_ePlusOnce j phase c

/-- In particular the printed nonzero numerator cannot equal the defining numerator throughout the
parameter range: at zero phases and the symmetric W state the former is positive. -/
theorem printed_numerator_nonzero_example : 0 < printedLineNumerator 1 1 1 1 := by
  unfold printedLineNumerator
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

end QatlibQuantumEntanglement.Papers.DipoleGhzW16
