module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Supporting inequalities of the six-coordinate Pauli region

Jafarizadeh et al., arXiv:0901.4510v1, Example 1, Eqs. (2.3)–(2.4).
The six product-state coordinates are the displayed monomials in
the three local Bloch vectors. Each signed objective with negative
sign product has maximum one on the local unit balls.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConvexAlgo09

/-- Convert the sign bits used in Eq. (2.4) into real coefficients. -/
def sign : Bool → ℝ
  | false => 1
  | true => -1

/-- The signed left side of Eq. (2.4) evaluated on the six Pauli product
correlations of three local Bloch vectors. -/
def signedPauliScore (a b c : Fin 3 → ℝ) (p q r s t : Bool) : ℝ :=
  sign p * a 0 * b 0 * c 0 + sign q * a 0 * b 1 * c 1 +
    sign r * a 1 * b 0 * c 2 + sign s * a 1 * b 2 * c 1 +
    sign t * a 2 * b 1 * c 2 -
    (sign p * sign q * sign r * sign s * sign t) * a 2 * b 2 * c 0

private theorem four_squares (b c : Fin 3 → ℝ) (p q r s t : Bool) :
    let x := sign p * b 0 * c 0 + sign q * b 1 * c 1
    let y := sign r * b 0 * c 2 + sign s * b 2 * c 1
    let z := sign t * b 1 * c 2 -
      (sign p * sign q * sign r * sign s * sign t) * b 2 * c 0
    let w := b 0 * c 1 - (sign p * sign q) * b 1 * c 0 -
      (sign r * sign s) * b 2 * c 2
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 =
      (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> norm_num [sign] <;> ring

/-- Every inequality in Eq. (2.4) holds for three local Bloch vectors
in their unit balls. -/
theorem signedPauliScore_le_one (a b c : Fin 3 → ℝ) (p q r s t : Bool)
    (ha : ∑ i, a i ^ 2 ≤ 1) (hb : ∑ i, b i ^ 2 ≤ 1) (hc : ∑ i, c i ^ 2 ≤ 1) :
    signedPauliScore a b c p q r s t ≤ 1 := by
  let x := sign p * b 0 * c 0 + sign q * b 1 * c 1
  let y := sign r * b 0 * c 2 + sign s * b 2 * c 1
  let z := sign t * b 1 * c 2 -
    (sign p * sign q * sign r * sign s * sign t) * b 2 * c 0
  let w := b 0 * c 1 - (sign p * sign q) * b 1 * c 0 - (sign r * sign s) * b 2 * c 2
  have h4 : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (∑ i, b i ^ 2) * (∑ i, c i ^ 2) := by
    simpa only [Fin.sum_univ_three, add_assoc] using four_squares b c p q r s t
  have hbc : (∑ i, b i ^ 2) * (∑ i, c i ^ 2) ≤ 1 :=
    (mul_le_mul hb hc (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) zero_le_one).trans
      (by norm_num)
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
    linarith [sq_nonneg w]
  let v : Fin 3 → ℝ := ![x, y, z]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) a v
  have hv : ∑ i, v i ^ 2 ≤ 1 := by
    simpa [v, Fin.sum_univ_three, add_assoc] using hxyz
  have hav : (∑ i, a i ^ 2) * (∑ i, v i ^ 2) ≤ 1 :=
    (mul_le_mul ha hv (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) zero_le_one).trans
      (by norm_num)
  have hsq := hcs.trans hav
  have heq : (∑ i, a i * v i) = signedPauliScore a b c p q r s t := by
    simp [v, x, y, z, Fin.sum_univ_three, signedPauliScore]
    ring
  rw [heq] at hsq
  nlinarith

/-- Each orientation in Eq. (2.4) is supporting. Local vectors on one
coordinate axis attain equality. -/
theorem exists_signedPauliScore_eq_one (p q r s t : Bool) :
    ∃ a b c : Fin 3 → ℝ,
      (∑ i, a i ^ 2) = 1 ∧ (∑ i, b i ^ 2) = 1 ∧ (∑ i, c i ^ 2) = 1 ∧
      signedPauliScore a b c p q r s t = 1 := by
  refine ⟨![sign p, 0, 0], ![1, 0, 0], ![1, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
    cases p <;> norm_num [signedPauliScore, sign, Fin.sum_univ_three]

end QatlibQuantumEntanglement.Papers.ConvexAlgo09
