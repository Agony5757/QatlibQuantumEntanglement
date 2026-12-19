module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-qubit SLOCC invariants, explicit equivalences and counterexamples

ArXiv:0712.1876v3, Eqs. (2.2)–(3.1) and the explicit operator identities. Coefficients are indexed
by the sixteen computational basis vectors. The quadratic invariant (2.4) scales by the product of
the four determinants under arbitrary local `2×2` operators; (2.5) is its negative. The printed
`G_abcd` invariant values are checked algebraically. The stated `D₂` scaling law is false: two
explicit determinant-one shears change `D₂` from `2` to `6` and `−2`. The printed `φ₄` operators do
not have the claimed image, while the corrected diagonal operators give exactly `(1+i)φ₄`.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SloccNine07

/-- Qubit bits of a computational-basis index, most significant bit first. -/
def bit0 (i : Fin 16) : Fin 2 := ⟨(i.val / 8) % 2, Nat.mod_lt _ (by norm_num)⟩
def bit1 (i : Fin 16) : Fin 2 := ⟨(i.val / 4) % 2, Nat.mod_lt _ (by norm_num)⟩
def bit2 (i : Fin 16) : Fin 2 := ⟨(i.val / 2) % 2, Nat.mod_lt _ (by norm_num)⟩
def bit3 (i : Fin 16) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- General local action on a four-qubit coefficient vector. -/
def localApply (a b c d : Fin 2 → Fin 2 → ℂ) (v : Fin 16 → ℂ) : Fin 16 → ℂ := fun j =>
  ∑ i : Fin 16, a (bit0 j) (bit0 i) * b (bit1 j) (bit1 i) *
    c (bit2 j) (bit2 i) * d (bit3 j) (bit3 i) * v i

/-- Action of four diagonal one-qubit operators. -/
def diagonalApply (a b c d : Fin 2 → ℂ) (v : Fin 16 → ℂ) : Fin 16 → ℂ := fun i =>
  a (bit0 i) * b (bit1 i) * c (bit2 i) * d (bit3 i) * v i

/-- Determinant of a `2×2` complex matrix. -/
def det2 (a : Fin 2 → Fin 2 → ℂ) : ℂ := a 0 0 * a 1 1 - a 0 1 * a 1 0

/-- The invariant `I` in Eq. (2.4). -/
def invariantI (a : Fin 16 → ℂ) : ℂ :=
  a 0 * a 15 - a 1 * a 14 - (a 2 * a 13 - a 3 * a 12) -
    (a 4 * a 11 - a 5 * a 10) + (a 6 * a 9 - a 7 * a 8)

/-- The quadratic form printed as Eq. (2.5). -/
def printedI25 (a : Fin 16 → ℂ) : ℂ :=
  (a 2 * a 13 - a 3 * a 12) + (a 4 * a 11 - a 5 * a 10) -
    (a 0 * a 15 - a 1 * a 14) - (a 6 * a 9 - a 7 * a 8)

theorem printedI25_eq_neg_invariantI (a : Fin 16 → ℂ) : printedI25 a = -invariantI a := by
  unfold printedI25 invariantI
  ring

set_option maxRecDepth 16000 in
/-- Eq. (2.3): the invariant (2.4) is a relative invariant of weight one in every determinant. -/
theorem invariantI_localApply (v : Fin 16 → ℂ) (a b c d : Fin 2 → Fin 2 → ℂ) :
    invariantI (localApply a b c d v) = det2 a * det2 b * det2 c * det2 d * invariantI v := by
  norm_num [invariantI, localApply, det2, bit0, bit1, bit2, bit3, Fin.sum_univ_succ]
  ring

/-- The semi-invariant `D₂` exactly as defined in the Denotation. -/
def semiD2 (a : Fin 16 → ℂ) : ℂ :=
  (a 4 * a 7 - a 5 * a 6) * (a 8 * a 11 - a 9 * a 10) -
    (a 0 * a 3 - a 1 * a 2) * (a 12 * a 15 - a 13 * a 14)

/-- The semi-invariant `D₁`. -/
def semiD1 (a : Fin 16 → ℂ) : ℂ :=
  (a 1 * a 4 - a 0 * a 5) * (a 11 * a 14 - a 10 * a 15) -
    (a 3 * a 6 - a 2 * a 7) * (a 9 * a 12 - a 8 * a 13)

/-- The semi-invariant `D₃`. -/
def semiD3 (a : Fin 16 → ℂ) : ℂ :=
  (a 3 * a 5 - a 1 * a 7) * (a 10 * a 12 - a 8 * a 14) -
    (a 2 * a 4 - a 0 * a 6) * (a 11 * a 13 - a 9 * a 15)

/-- The first auxiliary invariant `F₁`. -/
def auxiliaryF1 (a : Fin 16 → ℂ) : ℂ :=
  (a 0 * a 7 - a 2 * a 5 - a 1 * a 6 + a 3 * a 4) ^ 2 -
    4 * (a 2 * a 4 - a 0 * a 6) * (a 3 * a 5 - a 1 * a 7)

/-- Auxiliary invariant `F₉`. -/
def auxiliaryF9 (a : Fin 16 → ℂ) : ℂ :=
  (a 0 * a 15 - a 2 * a 13 + a 1 * a 14 - a 3 * a 12) ^ 2 -
    4 * (a 0 * a 14 - a 2 * a 12) * (a 1 * a 15 - a 3 * a 13)

/-- Auxiliary invariant `F₁₀`. -/
def auxiliaryF10 (a : Fin 16 → ℂ) : ℂ :=
  (a 4 * a 11 - a 7 * a 8 - a 5 * a 10 + a 6 * a 9) ^ 2 -
    4 * (a 7 * a 9 - a 5 * a 11) * (a 6 * a 8 - a 4 * a 10)

/-- Verstraete's `G_abcd` family in the computational basis. -/
noncomputable def gState (a b c d : ℂ) : Fin 16 → ℂ :=
  ![(a + d) / 2, 0, 0, (a - d) / 2, 0, (b + c) / 2, (b - c) / 2, 0,
    0, (b - c) / 2, (b + c) / 2, 0, (a - d) / 2, 0, 0, (a + d) / 2]

/-- The invariant values (3.1), including `F₁,F₉,F₁₀`; the remaining `Fᵢ` are index symmetries. -/
theorem gState_invariants (a b c d : ℂ) :
    invariantI (gState a b c d) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2 ∧
    semiD1 (gState a b c d) = (a * c + b * d) * (a * b + c * d) / 4 ∧
    semiD2 (gState a b c d) =
      (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (-a ^ 2 + b ^ 2 - c ^ 2 + d ^ 2) / 16 ∧
    semiD3 (gState a b c d) = -(-a * c + b * d) * (a * b - c * d) / 4 ∧
    auxiliaryF1 (gState a b c d) = (b ^ 2 - c ^ 2) * (a ^ 2 - d ^ 2) / 4 ∧
    auxiliaryF9 (gState a b c d) = a ^ 2 * d ^ 2 ∧
    auxiliaryF10 (gState a b c d) = b ^ 2 * c ^ 2 := by
  norm_num [invariantI, semiD1, semiD2, semiD3, auxiliaryF1, auxiliaryF9, auxiliaryF10, gState]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- A determinant-one shear on the second qubit, `|1⟩→|0⟩+|1⟩`. -/
def shearQ2 (v : Fin 16 → ℂ) : Fin 16 → ℂ := fun i =>
  if (i.val / 4) % 2 = 0 then v i + v (i + 4) else v i

/-- The same determinant-one shear on the first qubit. -/
def shearQ1 (v : Fin 16 → ℂ) : Fin 16 → ℂ := fun i =>
  if (i.val / 8) % 2 = 0 then v i + v (i + 8) else v i

/-- Counterexample `-|1011⟩-|0100⟩+2|1100⟩+2|0111⟩+|1000⟩`. -/
def d2Counterexample : Fin 16 → ℂ := ![0, 0, 0, 0, -1, 0, 0, 2, 1, 0, 0, -1, 2, 0, 0, 0]

theorem d2Counterexample_value : semiD2 d2Counterexample = 2 := by
  norm_num [semiD2, d2Counterexample]

/-- The second-qubit shear changes `D₂` from `2` to `6`. -/
theorem d2Counterexample_shearQ2_coeffs : shearQ2 d2Counterexample =
    ![-1, 0, 0, 2, -1, 0, 0, 2, 3, 0, 0, -1, 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [shearQ2, d2Counterexample]

theorem d2Counterexample_shearQ2 : semiD2 (shearQ2 d2Counterexample) = 6 := by
  rw [d2Counterexample_shearQ2_coeffs]
  norm_num [semiD2]

/-- The first-qubit shear changes the same `D₂` to `−2`. -/
theorem d2Counterexample_shearQ1 : semiD2 (shearQ1 d2Counterexample) = -2 := by
  norm_num [semiD2, shearQ1, d2Counterexample]

/-- The shears have determinant one, so all printed determinant-squared factors are one. -/
theorem shear_determinant_one : det2 ![![1, 1], ![0, 1]] = 1 := by
  norm_num [det2]

/-- `|φ₄⟩` with the normalization used in Sec. 3.1. -/
noncomputable def phi4 : Fin 16 → ℂ :=
  ![1 / 2, 0, 0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 1 / 2, 0, 0, -1 / 2]

/-- The representative `G(1,0,0,i)` of class A1.2. -/
noncomputable def a12Representative : Fin 16 → ℂ := gState 1 0 0 Complex.I

/-- The corrected diagonal operators give `(1+i)φ₄`, coefficient by coefficient. -/
theorem corrected_phi4 :
    diagonalApply ![1, Complex.I] ![1, 1] ![1, Complex.I] ![1, 1] a12Representative =
      (1 + Complex.I) • phi4 := by
  funext i
  fin_cases i <;>
    norm_num [diagonalApply, a12Representative, gState, phi4, bit0, bit1, bit2, bit3,
      Complex.I_mul_I, Complex.I_sq] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- The printed image is not `φ₄`, even up to a global scalar. -/
theorem printed_phi4_not_scalar_multiple (lambda : ℂ) :
    diagonalApply ![Complex.I, 1] ![1, 1] ![1 - Complex.I, 1] ![1, -(1 + Complex.I)]
      a12Representative ≠ lambda • phi4 := by
  intro h
  have h0 := congrFun h 0
  have h3 := congrFun h 3
  norm_num [diagonalApply, a12Representative, gState, phi4, bit0, bit1, bit2, bit3,
    Complex.I_mul_I] at h0 h3
  ring_nf at h0 h3
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hi3] at h0 h3
  ring_nf at h0 h3
  exact Complex.I_ne_zero (by linear_combination (1 / 2) * h0 - (1 / 2) * h3)

/-- Diagonal identity behind the B1.1 equivalence in Sec. 4.1. -/
theorem b11_diagonal_identity (a : ℂ) :
    diagonalApply ![1, a] ![a, 1] ![1, 1] ![1, 1]
      ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1] =
      ![a, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, a] := by
  funext i
  fin_cases i <;> norm_num [diagonalApply, bit0, bit1, bit2, bit3]

end QatlibQuantumEntanglement.Papers.SloccNine07
