module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The deterministic local bound of the first four-setting table

Brunner and Gisin, arXiv:0711.3362v3, Eq. (5) and Appendix A, I4422¹.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FourSetting07

/-- Each deterministic response either selects the event or omits it. -/
def indicator (b : Bool) : ℤ := if b then 1 else 0

/-- The first table's Alice marginal coefficients. -/
def left : Fin 4 → ℤ := ![-1,-1,-1,0]

/-- The first table's Bob marginal coefficients. -/
def right : Fin 4 → ℤ := ![-1,-1,-1,0]

/-- The coefficients of joint events in Appendix A. -/
def joint : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,1;0,1,-1,1;1,-1,-1,1;1,1,1,-1]

/-- For a fixed Bob response, one coefficient multiplies each
of Alice's four event indicators. -/
def rowWeight (b : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  left i + ∑ j, joint i j * indicator (b j)

/-- The exact scalar score with Bob's marginal and Alice's weighted rows. -/
def score (a b : Fin 4 → Bool) : ℤ :=
  (∑ j, right j * indicator (b j)) + ∑ i, indicator (a i) * rowWeight b i

private theorem row_le (b : Bool) (q : ℤ) : indicator b * q ≤ max 0 q := by
  cases b
  · simp [indicator]
  · simp [indicator]

private theorem bob_max_four (b₀ b₁ b₂ b₃ : Bool) :
    let b : Fin 4 → Bool := ![b₀,b₁,b₂,b₃]
    (∑ j, right j * indicator (b j)) + ∑ i, max 0 (rowWeight b i) ≤ 0 := by
  unfold rowWeight
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    norm_num [Fin.sum_univ_four, indicator, left,right,joint]

/-- The actual four-setting table is bounded by zero for every one
of its 256 deterministic local choices. -/
theorem score_le_zero (a b : Fin 4 → Bool) : score a b ≤ 0 := by
  have hb : ![b 0,b 1,b 2,b 3] = b := by
    funext i
    fin_cases i <;> rfl
  have hm : (∑ j, right j * indicator (b j)) + ∑ i, max 0 (rowWeight b i) ≤ 0 := by
    have h := bob_max_four (b 0) (b 1) (b 2) (b 3)
    dsimp only at h
    rw [hb] at h
    exact h
  have hs : (∑ i, indicator (a i) * rowWeight b i) ≤ ∑ i, max 0 (rowWeight b i) :=
    Finset.sum_le_sum fun i _ => row_le (a i) (rowWeight b i)
  unfold score
  exact (add_le_add_right hs _).trans hm

/-- The zero event assignment attains the listed bound. -/
theorem score_attained : score (fun _ => false) (fun _ => false) = 0 := by
  simp [score, indicator]

end QatlibQuantumEntanglement.Papers.FourSetting07
