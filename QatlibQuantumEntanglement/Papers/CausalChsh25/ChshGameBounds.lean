module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite CHSH game benchmarks and the vector bound

The mathematical game and correlation models in arXiv:2512.18105v1, §§2 and 4.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CausalChsh25

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    ∑ a, f a = f false + f true := by
  classical
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv]
  simp

/-- A CHSH round wins exactly when the parity of the outputs equals the
conjunction of the inputs. -/
def wins (x y a b : Bool) : Bool := (a ^^ b) == (x && y)

/-- Number of winning input pairs for a deterministic local strategy. -/
def winCount (a b : Bool → Bool) : ℕ :=
  ∑ x, ∑ y, if wins x y (a x) (b y) then 1 else 0

/-- The deterministic classical bound is three out of four inputs. -/
theorem classical_winCount_le (a b : Bool → Bool) : winCount a b ≤ 3 := by
  rw [winCount, sum_bool, sum_bool, sum_bool]
  cases ha0 : a false <;> cases ha1 : a true <;> cases hb0 : b false <;> cases hb1 : b true <;>
    norm_num [wins, ha0, ha1, hb0, hb1]

/-- All-zero answers attain the deterministic upper bound. -/
theorem classical_winCount_attained : winCount (fun _ => false) (fun _ => false) = 3 := by
  rw [winCount, sum_bool, sum_bool, sum_bool]
  decide

/-- Finite shared randomness leaves the classical win probability at most three quarters. -/
theorem local_win_probability_le {Λ : Type*} [Fintype Λ] (q : Λ → ℝ)
    (hq : ∀ l, 0 ≤ q l) (ht : ∑ l, q l = 1) (a b : Λ → Bool → Bool) :
    (∑ l, q l * ((winCount (a l) (b l) : ℝ) / 4)) ≤ 3 / 4 := by
  calc
    _ ≤ ∑ l, q l * (3 / 4) := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (hq l)
      have h : (winCount (a l) (b l) : ℝ) ≤ 3 := by
        exact_mod_cast classical_winCount_le (a l) (b l)
      linarith
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- The canonical non-signaling perfect-win probability table. -/
noncomputable def prBox (x y a b : Bool) : ℝ :=
  if wins x y a b then 1 / 2 else 0

/-- Alice's marginal of the PR table is uniform for both Bob inputs. -/
theorem prBox_left_marginal (x y a : Bool) : ∑ b, prBox x y a b = 1 / 2 := by
  cases x <;> cases y <;> cases a <;> norm_num [prBox, wins, sum_bool]

/-- Bob's marginal of the PR table is uniform for both Alice inputs. -/
theorem prBox_right_marginal (x y b : Bool) : ∑ a, prBox x y a b = 1 / 2 := by
  cases x <;> cases y <;> cases b <;> norm_num [prBox, wins, sum_bool]

/-- The PR table assigns total probability one to winning outputs at
each input pair. -/
theorem prBox_win_probability (x y : Bool) :
    (∑ a, ∑ b, if wins x y a b then prBox x y a b else 0) = 1 := by
  cases x <;> cases y <;> norm_num [prBox, wins, sum_bool]

/-- The reference quantum correlation model: real Hilbert-space
unit-ball vectors give the usual CHSH bound. -/
theorem vector_tsirelson_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u' v v' : E) (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    |inner ℝ u (v + v') + inner ℝ u' (v - v')| ≤ 2 * Real.sqrt 2 := by
  have hplus := (abs_real_inner_le_norm u (v + v')).trans
    (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg (v + v')))
  have hminus := (abs_real_inner_le_norm u' (v - v')).trans
    (by simpa using mul_le_mul_of_nonneg_right hu' (norm_nonneg (v - v')))
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 1)).mpr hv
  have hv2' : ‖v'‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg v') (by norm_num : (0 : ℝ) ≤ 1)).mpr hv'
  have hpara := parallelogram_law_with_norm ℝ v v'
  have hs : (‖v + v'‖ + ‖v - v'‖) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    nlinarith [sq_nonneg (‖v + v'‖ - ‖v - v'‖), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := (abs_add_le _ _).trans (add_le_add hplus hminus)
  exact hsum.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hs)

end QatlibQuantumEntanglement.Papers.CausalChsh25
