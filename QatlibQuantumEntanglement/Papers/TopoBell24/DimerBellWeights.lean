module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted CHSH links in a finite dimer covering

Emonts et al., arXiv:2405.14587v1, Eqs. (10) and (12), balanced dimer links.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TopoBell24

/-- The two outcomes are signed by the measurement bit. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The local CHSH value on one link of a dimer lattice. -/
def link (a b : Bool → Bool) : ℝ :=
  sign (a false)*sign (b false) + sign (a false)*sign (b true) +
    sign (a true)*sign (b false) - sign (a true)*sign (b true)

private theorem link_four (a₀ a₁ b₀ b₁ : Bool) :
    |link (fun x => if x then a₁ else a₀) (fun x => if x then b₁ else b₀)| = 2 := by
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> norm_num [link,sign]

/-- Every deterministic link has absolute score two. -/
theorem link_abs (a b : Bool → Bool) : |link a b| = 2 := by
  have hh (f : Bool → Bool) : (fun x => if x then f true else f false) = f := by
    funext x
    cases x <;> rfl
  simpa only [hh] using link_four (a false) (a true) (b false) (b true)

variable {L V : Type*} [Fintype L]

/-- A finite list of strong and weak links has the two dimer couplings
1+ε and 1−ε on the corresponding arrays of endpoints. -/
def dimerScore (ε : ℝ) (strong weak : L → V × V) (a : V → Bool → Bool) : ℝ :=
  ∑ i, ((1+ε)*link (a (strong i).1) (a (strong i).2) +
    (1-ε)*link (a (weak i).1) (a (weak i).2))

/-- Balanced counts of strong and weak links give the exact uniform
deterministic upper limit for the weighted CHSH sum. -/
theorem dimer_abs_le (ε : ℝ) (strong weak : L → V × V) (a : V → Bool → Bool)
    (h₀ : 0 ≤ 1+ε) (h₁ : 0 ≤ 1-ε) :
    |dimerScore ε strong weak a| ≤ 4 * Fintype.card L := by
  unfold dimerScore
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : L, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₁,link_abs,link_abs]
      linarith
    _ = _ := by simp [mul_comm]

/-- A single common all-positive assignment attains the deterministic
bound on all links, including overlapping endpoints. -/
theorem dimer_attained (ε : ℝ) (strong weak : L → V × V) :
    dimerScore ε strong weak (fun _ _ => false) = 4 * Fintype.card L := by
  have h : (1+ε)*2+(1-ε)*2=4 := by ring
  have hlink : link (fun _ => false) (fun _ => false) = 2 := by norm_num [link,sign]
  simp [dimerScore,hlink,h,mul_comm]

/-- At full dimer strength only the strong-link scores remain. -/
theorem dimer_complete (strong weak : L → V × V) (a : V → Bool → Bool) :
    dimerScore 1 strong weak a = 2 * ∑ i, link (a (strong i).1) (a (strong i).2) := by
  norm_num [dimerScore,Finset.mul_sum]

end QatlibQuantumEntanglement.Papers.TopoBell24
