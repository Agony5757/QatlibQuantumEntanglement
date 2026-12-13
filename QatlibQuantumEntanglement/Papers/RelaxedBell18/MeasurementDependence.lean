module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relaxed CHSH with separate measurement dependence

Friedman et al., arXiv:1809.01307v2, Eqs. (13)–(14) and (22)–(25).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RelaxedBell18

open scoped BigOperators

variable {H : Type*} [Fintype H]

/-- The deterministic response sign associated with an output bit. -/
def sign (a : Bool) : ℝ := if a then -1 else 1

/-- Equation (6) for finite hidden labels, in the paper's unhalved convention. -/
noncomputable def distance (p q : H → ℝ) : ℝ := ∑ h, |p h - q h|

/-- The four-term expression before taking the absolute value in Eq. (22). -/
def score (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool) : ℝ :=
  ∑ h, (p false false h * sign (a false h) * sign (b false h) +
    p false true h * sign (a false h) * sign (b true h) +
    p true false h * sign (a true h) * sign (b false h) -
    p true true h * sign (a true h) * sign (b true h))

private theorem base_abs_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a a' b b' : Bool) :
    |x * sign a * (sign b + sign b') + y * sign a' * (sign b - sign b')| ≤
      x + y + |x - y| := by
  have hx' := le_abs_self (x - y)
  have hy' := neg_le_abs (x - y)
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    norm_num [sign, abs_of_nonneg hx, abs_of_nonneg hy] <;> linarith

private theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

private theorem pointwise_abs_le (x y u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a a' b b' : Bool) :
    |x * sign a * sign b + u * sign a * sign b' + y * sign a' * sign b -
      v * sign a' * sign b'| ≤ x + y + |x - y| + |u - x| + |v - y| := by
  have reassemble :
      x * sign a * sign b + u * sign a * sign b' + y * sign a' * sign b -
        v * sign a' * sign b' =
      (x * sign a * (sign b + sign b') + y * sign a' * (sign b - sign b')) +
        (u - x) * sign a * sign b' + (-((v - y) * sign a' * sign b')) := by ring
  rw [reassemble]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg, abs_mul, abs_mul, sign_abs, sign_abs, mul_one, mul_one]
  have h := abs_add_le
    (x * sign a * (sign b + sign b') + y * sign a' * (sign b - sign b'))
    ((u - x) * sign a * sign b')
  rw [abs_mul, abs_mul, sign_abs, sign_abs, mul_one, mul_one] at h
  linarith [base_abs_le x y hx hy a a' b b']

/-- The finite row-anchored upper bound before replacing the distances by
the two separate measurement-dependence maxima. -/
theorem score_abs_le_distances (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x y h, 0 ≤ p x y h) (hn : ∀ x y, ∑ h, p x y h = 1) :
    |score p a b| ≤ 2 + distance (p false false) (p true false) +
      distance (p false true) (p false false) + distance (p true true) (p true false) := by
  unfold score distance
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ h, (p false false h + p true false h + |p false false h - p true false h| +
      |p false true h - p false false h| + |p true true h - p true false h|) := by
        exact Finset.sum_le_sum fun h _ =>
          pointwise_abs_le _ _ _ _ (hp false false h) (hp true false h) _ _ _ _
    _ = _ := by simp only [Finset.sum_add_distrib, hn, one_add_one_eq_two]

/-- The finite form of one of the observer-specific upper bounds. -/
theorem score_abs_le_dependence (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x y h, 0 ≤ p x y h) (hn : ∀ x y, ∑ h, p x y h = 1) :
    |score p a b| ≤
      2 + max (distance (p false false) (p true false)) (distance (p false true) (p true true)) +
        2 * max (distance (p false true) (p false false))
          (distance (p true true) (p true false)) := by
  have h₁ := le_max_left (distance (p false false) (p true false))
    (distance (p false true) (p true true))
  have h₂ := le_max_left (distance (p false true) (p false false))
    (distance (p true true) (p true false))
  have h₃ := le_max_right (distance (p false true) (p false false))
    (distance (p true true) (p true false))
  linarith [score_abs_le_distances p a b hp hn]

/-- If Bob's setting leaves the distribution unchanged, only the Alice
distance contributes to the relaxed bound. -/
theorem score_abs_le_alice_only (p : Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x h, 0 ≤ p x h) (hn : ∀ x, ∑ h, p x h = 1) :
    |score (fun x _ => p x) a b| ≤ 2 + distance (p false) (p true) := by
  have h := score_abs_le_distances (fun x _ => p x) a b (fun x _ => hp x) (fun x _ => hn x)
  simpa [distance] using h

/-- The largest unhalved distance obtained by varying Alice's setting. -/
noncomputable def aliceDependence (p : Bool → Bool → H → ℝ) : ℝ :=
  max (distance (p false false) (p true false)) (distance (p false true) (p true true))

/-- The largest unhalved distance obtained by varying Bob's setting. -/
noncomputable def bobDependence (p : Bool → Bool → H → ℝ) : ℝ :=
  max (distance (p false false) (p false true)) (distance (p true false) (p true true))

private theorem distance_symm (p q : H → ℝ) : distance p q = distance q p := by
  unfold distance
  exact Finset.sum_congr rfl fun h _ => abs_sub_comm (p h) (q h)

/-- The algebraic ceiling follows from the normalized mass of the four
setting distributions. -/
theorem score_abs_le_four (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x y h, 0 ≤ p x y h) (hn : ∀ x y, ∑ h, p x y h = 1) :
    |score p a b| ≤ 4 := by
  have weight (q : ℝ) (hq : 0 ≤ q) (s t : Bool) : |q * sign s * sign t| = q := by
    simp [abs_mul, abs_of_nonneg hq, sign_abs]
  unfold score
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ h, (p false false h + p false true h + p true false h + p true true h) := by
      apply Finset.sum_le_sum
      intro h _
      let x := p false false h * sign (a false h) * sign (b false h)
      let y := p false true h * sign (a false h) * sign (b true h)
      let u := p true false h * sign (a true h) * sign (b false h)
      let v := p true true h * sign (a true h) * sign (b true h)
      change |x + y + u - v| ≤ _
      rw [sub_eq_add_neg]
      refine (abs_add_le ..).trans ?_
      have huv := abs_add_le (x + y) u
      have hxy := abs_add_le x y
      dsimp [x, y, u, v] at *
      simp only [abs_neg, weight _ (hp _ _ _)] at *
      linarith
    _ = 4 := by simp only [Finset.sum_add_distrib, hn]; norm_num

/-- Equations (24)–(25) hold for arbitrary finite hidden spaces,
including the symmetric dependence maximum and the algebraic ceiling. -/
theorem score_abs_le_relaxed (p : Bool → Bool → H → ℝ) (a b : Bool → H → Bool)
    (hp : ∀ x y h, 0 ≤ p x y h) (hn : ∀ x y, ∑ h, p x y h = 1) :
    |score p a b| ≤ 2 + min (aliceDependence p + bobDependence p +
      min (aliceDependence p) (bobDependence p)) 2 := by
  let transpose := fun x y => p y x
  have hscore : score transpose b a = score p a b := by
    unfold score
    apply Finset.sum_congr rfl
    intro h _
    dsimp [transpose]
    ring
  have h₁ : |score p a b| ≤ 2 + aliceDependence p + 2 * bobDependence p := by
    simpa only [aliceDependence, bobDependence, distance_symm (p false true) (p false false),
      distance_symm (p true true) (p true false)] using score_abs_le_dependence p a b hp hn
  have h₂ : |score p a b| ≤ 2 + bobDependence p + 2 * aliceDependence p := by
    have h := score_abs_le_dependence transpose b a (fun x y => hp y x) (fun x y => hn y x)
    simpa only [hscore, transpose, aliceDependence, bobDependence,
      distance_symm (p true false) (p false false),
      distance_symm (p true true) (p false true)] using h
  have h₄ := score_abs_le_four p a b hp hn
  by_cases h : aliceDependence p ≤ bobDependence p
  · rw [min_eq_left h]
    by_cases h' : aliceDependence p + bobDependence p + aliceDependence p ≤ 2
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right (le_of_not_ge h')]
      linarith
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : aliceDependence p + bobDependence p + bobDependence p ≤ 2
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right (le_of_not_ge h')]
      linarith

end QatlibQuantumEntanglement.Papers.RelaxedBell18
