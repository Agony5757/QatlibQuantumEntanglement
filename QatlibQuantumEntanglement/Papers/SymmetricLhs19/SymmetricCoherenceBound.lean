module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The finite symmetric hidden-state transition bound

ArXiv:1911.07517v3, §III Eqs. (5)–(6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymmetricLhs19

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped ComplexOrder

/-- A normalized positive qubit block has coherence magnitude at
most one half. -/
theorem qubit_coherence_le_half (a d : ℝ) (z : ℂ)
    (h : (pairBlock a d z).PosSemidef) (htrace : a+d = 1) : ‖z‖ ≤ 1/2 := by
  have hz := ((pairBlock_posSemidef_iff a d z).mp h).2.2
  rw [Complex.normSq_eq_norm_sq] at hz
  apply (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  have hs : (a+d)^2 = 1 := by rw [htrace]; norm_num
  nlinarith only [hz, hs, sq_nonneg (a-d)]

/-- Finite normalized mixtures of products of local qubit coherences
satisfy the quarter bound in the symmetric hidden-state model. -/
theorem hidden_coherence_le_quarter {S : Type*} [Fintype S] (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hn : ∑ s, p s = 1)
    (a d b e : S → ℝ) (z w : S → ℂ)
    (hz : ∀ s, (pairBlock (a s) (d s) (z s)).PosSemidef)
    (hw : ∀ s, (pairBlock (b s) (e s) (w s)).PosSemidef)
    (htz : ∀ s, a s+d s=1) (htw : ∀ s, b s+e s=1) :
    (∑ s, p s * (‖z s‖ * ‖w s‖)) ≤ 1/4 := by
  calc
    _ ≤ ∑ s, p s * (1/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hp s)
      have h₁ := qubit_coherence_le_half _ _ _ (hz s) (htz s)
      have h₂ := qubit_coherence_le_half _ _ _ (hw s) (htw s)
      calc
        _ ≤ (1/2 : ℝ) * (1/2 : ℝ) :=
          mul_le_mul h₁ h₂ (norm_nonneg (w s)) (by norm_num)
        _ = _ := by norm_num
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

/-- The even Bell state has transition amplitude one half between
its two supported Schmidt labels, exceeding the quarter model bound. -/
theorem even_bell_coherence :
    ‖(QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.maximallyEntangledProjector
        (I := Fin 2)) (0,0) (1,1)‖ = 1/2 := by
  open Qatlib.Foundations.PPTMatrix.OperatorCones in
  norm_num [QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.maximallyEntangledProjector,
    pureState, Matrix.vecMulVec_apply]

end QatlibQuantumEntanglement.Papers.SymmetricLhs19
