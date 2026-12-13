module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed bilateral sharpness and the CHSH scaling threshold

Ghosh et al., arXiv:2312.15705v2, §II and the identical sharpness case.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AllIncompat23

open QatlibQuantumEntanglement.Papers.CausalChsh25

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite vector score when each party scales its two observables
by a common nonnegative sharpness parameter. -/
def score (a a' b b' : E) : ℝ :=
  inner ℝ a (b+b') + inner ℝ a' (b-b')

/-- The entire Bell score is bilinear in the two site sharpnesses. -/
theorem score_smul (a a' b b' : E) (s t : ℝ) :
    score (s • a) (s • a') (t • b) (t • b') = s*t*score a a' b b' := by
  simp only [score, ← smul_add, ← smul_sub, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- The vector model has scaled Tsirelson value at most the local
bound whenever the product of sharpnesses is at most 1/√2. -/
theorem scaled_score_abs_le_two (a a' b b' : E) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : ‖a‖≤1) (ha' : ‖a'‖≤1) (hb : ‖b‖≤1) (hb' : ‖b'‖≤1)
    (h : (s*t)*Real.sqrt 2 ≤ 1) :
    |score (s • a) (s • a') (t • b) (t • b')| ≤ 2 := by
  have hT := vector_tsirelson_bound a a' b b' ha ha' hb hb'
  rw [score_smul,abs_mul,abs_of_nonneg (mul_nonneg hs ht)]
  unfold score
  exact (mul_le_mul_of_nonneg_left hT (mul_nonneg hs ht)).trans (by linarith)

end QatlibQuantumEntanglement.Papers.AllIncompat23
