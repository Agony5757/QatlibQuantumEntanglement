module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Werner star-network GHZ coherence attenuation and printed Eq. (18) overlap

ArXiv:1912.08874v1, §III Eq. (16) and §IV A Eq. (18).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpreadNet19

/-- Off-diagonal coherence magnitude of a two-qubit Werner state `p |ψ⁻⟩⟨ψ⁻| + (1-p) I/4`
from Eq. (16) is `p / 2`. -/
noncomputable def wernerOffDiag (p : ℝ) : ℝ :=
  -p / 2

/-- Normalized central-GHZ off-diagonal coherence of the `N`-arm Werner star
network obtained by dividing the `N`-copy amplitude `(1/2) (-p/2)^N` by the
uniform GHZ outcome probability `2^{-N}`. -/
noncomputable def starGhzCoherence (N : ℕ) (p : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (wernerOffDiag p) ^ N) / ((1 / 2 : ℝ) ^ N)

/-- The `N`-arm star GHZ off-diagonal coherence simplifies to `(1/2) (-p)^N`. -/
theorem starGhzCoherence_eq (N : ℕ) (p : ℝ) :
    starGhzCoherence N p = (1 / 2 : ℝ) * (-p) ^ N := by
  unfold starGhzCoherence wernerOffDiag
  have h : (-p / 2 : ℝ) ^ N = (-p) ^ N * (1 / 2 : ℝ) ^ N := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h]
  have hne : ((1 / 2 : ℝ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hne]

/-- The two printed local-measurement vectors `|±⟩_l = cos θ |0⟩ ± e^{-iφ} sin θ |1⟩`
in Eq. (18), evaluated at `φ = 0` as real 2-component vectors. -/
noncomputable def printedLocalVec (sign : Bool) (θ : ℝ) : Fin 2 → ℝ
  | 0 => Real.cos θ
  | 1 => if sign then Real.sin θ else -Real.sin θ

/-- Real inner product `⟨+|−⟩` of the two printed vectors in Eq. (18) equals `cos(2θ)`. -/
theorem printed_eq18_overlap (θ : ℝ) :
    printedLocalVec true θ 0 * printedLocalVec false θ 0 +
      printedLocalVec true θ 1 * printedLocalVec false θ 1 =
      Real.cos (2 * θ) := by
  simp only [printedLocalVec, ↓reduceIte, Bool.false_eq_true]
  rw [Real.cos_two_mul']
  ring

/-- At `θ = 0` (and `θ = π / 2`), the printed vectors in Eq. (18) are not orthogonal. -/
theorem printed_eq18_not_orthogonal :
    (printedLocalVec true 0 0 * printedLocalVec false 0 0 +
        printedLocalVec true 0 1 * printedLocalVec false 0 1 = 1) ∧
      (printedLocalVec true (Real.pi / 2) 0 * printedLocalVec false (Real.pi / 2) 0 +
        printedLocalVec true (Real.pi / 2) 1 * printedLocalVec false (Real.pi / 2) 1 = -1) := by
  constructor
  · rw [printed_eq18_overlap]
    norm_num
  · rw [printed_eq18_overlap]
    have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h, Real.cos_pi]

end QatlibQuantumEntanglement.Papers.SpreadNet19
