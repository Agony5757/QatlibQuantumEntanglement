module

public import QatlibQuantumEntanglement.Papers.SloccNine07.NineFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restricted SLOCC semi-invariant transformation laws

ArXiv:quant-ph/0701032v2, Eqs. (4)–(11). The four-qubit coefficient model is shared with
`SloccNine07`. The transformation laws are proved only under the identities on local operators
stated in the source. The normalized-GHZ evaluation in Lemma 1 is separated from the printed
unnormalized representative.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SloccSemi07

open QatlibQuantumEntanglement.Papers.SloccNine07

/-- The two-by-two identity operator. -/
def id2 : Fin 2 → Fin 2 → ℂ := fun i j => if i = j then 1 else 0

theorem det2_id2 : det2 id2 = 1 := by
  norm_num [det2, id2]

set_option maxRecDepth 16000 in
/-- Equation (4): the printed form `IV` is a weight-one relative invariant. -/
theorem iv_localApply (v : Fin 16 → ℂ) (a b c d : Fin 2 → Fin 2 → ℂ) :
    printedI25 (localApply a b c d v) =
      det2 a * det2 b * det2 c * det2 d * printedI25 v := by
  rw [printedI25_eq_neg_invariantI, printedI25_eq_neg_invariantI, invariantI_localApply]
  ring

set_option maxRecDepth 32000 in
/-- Equation (9): `D₁` with the first and third local operators fixed to the identity. -/
theorem d1_restricted_law (v : Fin 16 → ℂ) (b d : Fin 2 → Fin 2 → ℂ) :
    semiD1 (localApply id2 b id2 d v) = det2 b ^ 2 * det2 d ^ 2 * semiD1 v := by
  norm_num [semiD1, localApply, id2, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

set_option maxRecDepth 32000 in
/-- Equation (10): `D₂` with the first two local operators fixed to the identity. -/
theorem d2_restricted_law (v : Fin 16 → ℂ) (c d : Fin 2 → Fin 2 → ℂ) :
    semiD2 (localApply id2 id2 c d v) = det2 c ^ 2 * det2 d ^ 2 * semiD2 v := by
  norm_num [semiD2, localApply, id2, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

set_option maxRecDepth 32000 in
/-- Equation (11): `D₃` with the first and last local operators fixed to the identity. -/
theorem d3_restricted_law (v : Fin 16 → ℂ) (b c : Fin 2 → Fin 2 → ℂ) :
    semiD3 (localApply id2 b c id2 v) = det2 b ^ 2 * det2 c ^ 2 * semiD3 v := by
  norm_num [semiD3, localApply, id2, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

/-- The `F₁₀` polynomial printed in this paper. Its central signs differ from
`SloccNine07.auxiliaryF10`, so the two definitions are intentionally distinct. -/
def semiF10 (a : Fin 16 → ℂ) : ℂ :=
  (a 4 * a 11 - a 7 * a 8 + a 5 * a 10 - a 6 * a 9) ^ 2 -
    4 * (a 7 * a 9 - a 5 * a 11) * (a 6 * a 8 - a 4 * a 10)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 3200000 in
/-- The restricted determinant law for `F₉`. -/
theorem f9_restricted_law (v : Fin 16 → ℂ) (c d : Fin 2 → Fin 2 → ℂ) :
    auxiliaryF9 (localApply id2 id2 c d v) =
      det2 c ^ 2 * det2 d ^ 2 * auxiliaryF9 v := by
  norm_num [auxiliaryF9, localApply, id2, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

set_option maxRecDepth 64000 in
set_option maxHeartbeats 3200000 in
/-- The restricted determinant law for the printed `F₁₀`. -/
theorem f10_restricted_law (v : Fin 16 → ℂ) (c d : Fin 2 → Fin 2 → ℂ) :
    semiF10 (localApply id2 id2 c d v) =
      det2 c ^ 2 * det2 d ^ 2 * semiF10 v := by
  norm_num [semiF10, localApply, id2, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

/-- A GHZ pair with arbitrary common amplitude. -/
def ghzPair (a : ℂ) : Fin 16 → ℂ :=
  ![a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, a]

theorem ghzPair_f9 (a : ℂ) : auxiliaryF9 (ghzPair a) = a ^ 4 := by
  norm_num [auxiliaryF9, ghzPair]
  ring

theorem ghzPair_iv (a : ℂ) : printedI25 (ghzPair a) = -a ^ 2 := by
  norm_num [printedI25, ghzPair]
  ring

theorem ghzPair_dvalues (a : ℂ) :
    semiD1 (ghzPair a) = 0 ∧ semiD2 (ghzPair a) = 0 ∧ semiD3 (ghzPair a) = 0 := by
  norm_num [semiD1, semiD2, semiD3, ghzPair]

/-- The amplitudes printed in Lemma 1 give `F₉=1/16`, not `1/4`. -/
theorem printed_half_ghz_f9 : auxiliaryF9 (ghzPair (1 / 2)) = 1 / 16 := by
  rw [ghzPair_f9]
  norm_num

/-- With normalized GHZ amplitudes, the surviving quartic term is indeed `1/4`. -/
theorem normalized_ghz_f9 {a : ℂ} (ha : a ^ 2 = 1 / 2) :
    auxiliaryF9 (ghzPair a) = 1 / 4 := by
  rw [ghzPair_f9]
  calc
    a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = 1 / 4 := by rw [ha]; norm_num

theorem printed_half_ghz_normSq :
    (∑ i : Fin 16, Complex.normSq (ghzPair (1 / 2) i)) = 1 / 2 := by
  norm_num [ghzPair, Fin.sum_univ_succ, Complex.normSq]

/-- The unnormalized four-qubit W representative. -/
def w4 : Fin 16 → ℂ :=
  ![0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

theorem w4_semi_invariants :
    semiD1 w4 = 0 ∧ semiD2 w4 = 0 ∧ semiD3 w4 = 0 ∧
      auxiliaryF9 w4 = 0 ∧ semiF10 w4 = 0 ∧ printedI25 w4 = 0 := by
  norm_num [semiD1, semiD2, semiD3, auxiliaryF9, semiF10, printedI25, w4]

/-- The unnormalized `|C₄⟩` representative in Sec. 3.1. -/
def c4 : Fin 16 → ℂ :=
  ![0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0]

theorem c4_dvalues_nonzero :
    semiD1 c4 ≠ 0 ∧ semiD2 c4 ≠ 0 ∧ semiD3 c4 ≠ 0 := by
  norm_num [semiD1, semiD2, semiD3, c4]

/-- The five-qubit degenerate-class recursion evaluated at the proved lower bound `t(4)≥28`. -/
theorem degenerate_recursion_at_28 : 5 * 28 + 66 = 206 := by
  norm_num

end QatlibQuantumEntanglement.Papers.SloccSemi07
