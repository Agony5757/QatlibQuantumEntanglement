module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FIMAX syndrome acceptance and a binary low-fidelity branch

ArXiv:2502.09261v1, §5.3, steps 4–5 and the low-fidelity acceptance analysis.
The binary formulas isolate two competing accepted coset weights; they do not
reproduce the paper's numerical sampling percentages.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FimaxLow25

/-- FIMAX accepts precisely when the two syndrome outcomes differ by `smax`. -/
def syndromeAccept {d : ℕ} (a b s : ZMod d) : Prop := s = a - b

/-- The predicted syndrome difference is accepted. -/
theorem syndromeAccept_difference {d : ℕ} (a b : ZMod d) : syndromeAccept a b (a - b) := by
  rfl

/-- Acceptance is equivalent to recovering Alice's outcome from Bob's and `smax`. -/
theorem syndromeAccept_iff {d : ℕ} (a b s : ZMod d) :
    syndromeAccept a b s ↔ s + b = a := by
  unfold syndromeAccept
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    rw [← h]
    abel

/-- Accepted weight in a two-coset branch with target weight `F` and competitor `G`. -/
def binarySuccess (F G : ℝ) : ℝ := F ^ 2 + G ^ 2

/-- Conditional target fidelity in the two-coset branch. -/
noncomputable def binaryOutput (F G : ℝ) : ℝ := F ^ 2 / binarySuccess F G

/-- Positive target weight makes the two-coset acceptance probability positive. -/
theorem binarySuccess_pos {F G : ℝ} (hF : 0 < F) : 0 < binarySuccess F G := by
  unfold binarySuccess
  positivity

/-- Accepted target and competitor weights normalize to one. -/
theorem binary_weights_sum {F G : ℝ} (hF : 0 < F) :
    binaryOutput F G + G ^ 2 / binarySuccess F G = 1 := by
  unfold binaryOutput binarySuccess
  rw [← add_div]
  exact div_self (ne_of_gt (binarySuccess_pos (G := G) hF))

/-- The binary conditional target fidelity is at most one. -/
theorem binaryOutput_le_one {F G : ℝ} (hF : 0 < F) : binaryOutput F G ≤ 1 := by
  exact (div_le_one (binarySuccess_pos (G := G) hF)).mpr (by
    unfold binarySuccess
    nlinarith [sq_nonneg G])

/-- In the low-fidelity binary branch, accepting the larger coset improves fidelity. -/
theorem binaryOutput_improves {F G : ℝ}
    (hF0 : 0 < F) (hFhalf : F ≤ 1 / 2) (hG0 : 0 ≤ G) (hGF : G ≤ F) :
    F ≤ binaryOutput F G := by
  have hGsq : G ^ 2 ≤ F ^ 2 := by
    have h := mul_le_mul hGF hGF hG0 hF0.le
    nlinarith
  have hFsq : F ^ 2 ≤ F / 2 := by
    have h := mul_le_mul_of_nonneg_left hFhalf hF0.le
    nlinarith
  have hsum : binarySuccess F G ≤ F := by
    unfold binarySuccess
    linarith
  rw [binaryOutput, le_div_iff₀ (binarySuccess_pos (G := G) hF0)]
  simpa [pow_two] using mul_le_mul_of_nonneg_left hsum hF0.le

end QatlibQuantumEntanglement.Papers.FimaxLow25
