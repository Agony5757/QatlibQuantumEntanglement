module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A four-term Bell score for eight parties

Wu et al., arXiv:1302.6698v3, Eqs. (12)–(13).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CompactBell13

/-- Each of the eight parties supplies a deterministic sign for either setting. -/
abbrev Responses := Fin 8 → Bool → Bool

/-- The sign corresponding to the deterministic answer. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The source's four eight-site correlations in Eq. (13). -/
noncomputable def score (a : Responses) : ℝ :=
  let s := fun i j => sign (a i j)
  (s 0 false*s 1 false*s 2 false*s 3 false*s 4 false*s 5 false*s 6 false*s 7 false -
   s 0 true*s 1 true*s 2 false*s 3 true*s 4 false*s 5 false*s 6 false*s 7 false +
   s 0 true*s 1 true*s 2 true*s 3 false*s 4 true*s 5 true*s 6 true*s 7 true +
   s 0 false*s 1 false*s 2 true*s 3 true*s 4 true*s 5 true*s 6 true*s 7 true) / 2

/-- The sixteen local response bits enter the Bell polynomial through
two two-site products, the two fourth-site outcomes, and two five-site products. -/
theorem score_factor (a : Responses) :
    score a =
      let s := fun i j => sign (a i j)
      let u := s 0 false * s 1 false
      let v := s 0 true * s 1 true
      let c := s 2 false * s 4 false * s 5 false * s 6 false * s 7 false
      let d := s 2 true * s 4 true * s 5 true * s 6 true * s 7 true
      (c * (u * s 3 false - v * s 3 true) + d * (v * s 3 false + u * s 3 true)) / 2 := by
  unfold score
  dsimp only
  ring

private theorem sign_mul (a b : Bool) : sign a * sign b = sign (xor a b) := by
  cases a <;> cases b <;> norm_num [sign]

private theorem grouped_abs (a b c d e f : Bool) :
    |(sign e * (sign a * sign c - sign b * sign d) +
      sign f * (sign b * sign c + sign a * sign d)) / 2| = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> norm_num [sign]

/-- The four-term score has absolute local value one for every assignment. -/
theorem score_abs_eq_one (a : Responses) : |score a| = 1 := by
  rw [score_factor]
  dsimp only
  simpa only [sign_mul] using grouped_abs
    (a 0 false ^^ a 1 false) (a 0 true ^^ a 1 true) (a 3 false) (a 3 true)
    (a 2 false ^^ a 4 false ^^ a 5 false ^^ a 6 false ^^ a 7 false)
    (a 2 true ^^ a 4 true ^^ a 5 true ^^ a 6 true ^^ a 7 true)

/-- Exact quantum phase score in the equatorial GHZ model, in which each
correlation is the cosine of the total phase. Equal first settings and
the three displayed phase offsets give the source's factor of two. -/
theorem ghz_phase_score :
    (Real.cos 0 - Real.cos (Real.pi / 2 + Real.pi / 2) +
      Real.cos (Real.pi / 2 - Real.pi / 2) +
      Real.cos (-(Real.pi / 2) + Real.pi / 2)) / 2 = 2 := by
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  norm_num

end QatlibQuantumEntanglement.Papers.CompactBell13
