module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Deterministic score roots of three- and four-setting inequalities

The explicit coefficient tables in arXiv:0902.3534v1, Eqs. (7)–(9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiSetBell09

/-- Dichotomic local sign as an integer. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The source three-setting expression Eq. (7). -/
def threeValue (a b : Fin 3 → Bool) : ℤ :=
  let x := fun i => sign (a i)
  let y := fun i => sign (b i)
  x 1 * y 0 + x 0 * y 1 + x 2 * y 0 + x 0 * y 2 + x 2 * y 1 + x 1 * y 2 -
    x 0 * y 0 - x 1 * y 1 + x 0 + y 0 - x 1 - y 1

/-- The symmetric four-setting correlator without marginals in Eq. (8). -/
def fourValue (a b : Fin 4 → Bool) : ℤ :=
  let x := fun i => sign (a i)
  let y := fun i => sign (b i)
  x 0 * y 0 + x 1 * y 1 + x 0 * y 1 + x 1 * y 0 +
    x 0 * y 3 + x 3 * y 0 - x 1 * y 3 - x 3 * y 1 -
    2 * x 2 * y 2 + x 2 * y 0 + x 0 * y 2 + x 2 * y 1 + x 1 * y 2

/-- The four-setting correlator with margin terms in Eq. (9). -/
def fourMarginalValue (a b : Fin 4 → Bool) : ℤ :=
  let x := fun i => sign (a i)
  let y := fun i => sign (b i)
  x 0 + y 0 - x 0 * y 1 - x 1 * y 0 + x 2 * y 2 - x 3 * y 3 +
    x 2 * y 0 + x 0 * y 2 + x 2 * y 1 + x 1 * y 2 - y 3 - x 3 +
    x 3 * y 0 + x 0 * y 3 + x 3 * y 2 + x 2 * y 3

/-- The four possible deterministic scores of Eq. (7). -/
theorem three_roots (a b : Fin 3 → Bool) :
    threeValue a b = -8 ∨ threeValue a b = -4 ∨ threeValue a b = 0 ∨ threeValue a b = 4 := by
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    norm_num [threeValue, sign, ha0, ha1, ha2, hb0, hb1, hb2]

set_option maxHeartbeats 2200000 in
/-- The four possible deterministic scores of Eq. (8). -/
theorem four_roots (a b : Fin 4 → Bool) :
    fourValue a b = -6 ∨ fourValue a b = -2 ∨ fourValue a b = 2 ∨ fourValue a b = 6 := by
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;> cases ha3 : a 3 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3 <;>
    norm_num [fourValue, sign, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]

set_option maxHeartbeats 2800000 in
/-- The five possible deterministic scores of Eq. (9). -/
theorem fourMarginal_roots (a b : Fin 4 → Bool) :
    fourMarginalValue a b = -10 ∨ fourMarginalValue a b = -6 ∨ fourMarginalValue a b = -2 ∨
      fourMarginalValue a b = 2 ∨ fourMarginalValue a b = 6 := by
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;> cases ha3 : a 3 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3 <;>
    norm_num [fourMarginalValue, sign, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]

end QatlibQuantumEntanglement.Papers.MultiSetBell09
