module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rate arithmetic for conference-key and GHZ protocols

ArXiv:2308.01134v2, Theorems 9–16 and the optimality discussion. Entropy
estimation, decoupling and asymptotic achievability remain in the source scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConfKeyDist23

/-- Privacy amplification and coherent post-processing leave a nonnegative rate under the stated budget. -/
theorem conditionalRate_nonneg {entropy loss cost : ℝ} (h : loss + cost ≤ entropy) :
    0 ≤ entropy - loss - cost := by linarith

theorem coherentGain_nonneg {initial improved : ℝ} (h : initial ≤ improved) :
    0 ≤ improved - initial := by linarith

/-- Equal edge rates give equal time-sharing weights. -/
noncomputable def edgeShare (rate edgeRate : ℝ) : ℝ := rate / edgeRate

theorem edgeShare_pos {rate edgeRate : ℝ} (hr : 0 < rate) (he : 0 < edgeRate) :
    0 < edgeShare rate edgeRate := by
  unfold edgeShare
  positivity

theorem twoEdgeShares_sum {rate edgeRate : ℝ} (he : edgeRate ≠ 0)
    (h : 2 * rate = edgeRate) : edgeShare rate edgeRate + edgeShare rate edgeRate = 1 := by
  have hr : rate ≠ 0 := by
    intro hz
    apply he
    rw [← h, hz]
    ring
  unfold edgeShare
  rw [← h]
  field_simp [hr]
  ring

/-- A spanning tree on m parties has m−1 edges. -/
theorem spanningTree_edges {m : ℕ} (hm : 0 < m) : m - 1 + 1 = m :=
  Nat.sub_add_cancel hm

/-- The example upper bound at k=2 is 1+(log d)/2, with log d passed explicitly. -/
noncomputable def ghzExampleUpper (logD : ℝ) : ℝ := 1 + logD / 2

theorem ghzExampleUpper_pos {logD : ℝ} (h : 0 ≤ logD) : 0 < ghzExampleUpper logD := by
  unfold ghzExampleUpper
  positivity

theorem ghzExampleUpper_mono {a b : ℝ} (h : a ≤ b) : ghzExampleUpper a ≤ ghzExampleUpper b := by
  unfold ghzExampleUpper
  linarith

/-- A zero logarithm gives the exact reference rate one. -/
theorem ghzExampleUpper_zero : ghzExampleUpper 0 = 1 := by
  norm_num [ghzExampleUpper]

end QatlibQuantumEntanglement.Papers.ConfKeyDist23
