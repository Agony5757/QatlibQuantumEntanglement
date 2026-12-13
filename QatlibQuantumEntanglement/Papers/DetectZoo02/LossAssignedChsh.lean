module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unbiased CHSH reference threshold with independent losses

Massar et al., arXiv:quant-ph/0205130v2, §I, Table I and §II.C.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DetectZoo02

/-- A missing result is assigned the positive sign. The four detection
cases are weighted by independent identical efficiency. -/
def lossy (η C A B : ℝ) : ℝ :=
  η^2*C + η*(1-η)*A + (1-η)*η*B + (1-η)^2

/-- The unbiased Bell-pair model eliminates all single-click terms. -/
theorem lossy_unbiased (η C : ℝ) : lossy η C 0 0 = η^2*C + (1-η)^2 := by
  unfold lossy
  ring

/-- The four loss-assigned unbiased correlators preserve the signed
CHSH term up to the exact double-no-click offset. -/
theorem score_eq (η a b c d : ℝ) :
    lossy η a 0 0 + lossy η b 0 0 + lossy η c 0 0 - lossy η d 0 0 =
      η^2*(a+b+c-d)+2*(1-η)^2 := by
  simp only [lossy_unbiased]
  ring

/-- For strictly positive efficiency and the ideal CHSH value,
the reference model violates two above the threshold in Table I. -/
theorem threshold_iff (η : ℝ) (hη : 0 < η) :
    2 < η^2*(2*Real.sqrt 2)+2*(1-η)^2 ↔ 2/(1+Real.sqrt 2) < η := by
  have hp : 0 < 1+Real.sqrt 2 := by linarith [Real.sqrt_nonneg (2:ℝ)]
  have he : η^2*(2*Real.sqrt 2)+2*(1-η)^2-2 =
      (2*η)*(η*(1+Real.sqrt 2)-2) := by ring
  rw [div_lt_iff₀ hp, ← sub_pos, he, mul_pos_iff_of_pos_left (mul_pos (by norm_num) hη), sub_pos]

end QatlibQuantumEntanglement.Papers.DetectZoo02
