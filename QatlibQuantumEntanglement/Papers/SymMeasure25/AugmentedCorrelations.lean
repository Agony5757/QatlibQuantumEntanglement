module

public import QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs
import Mathlib.Tactic.NormNum

/-!
# Trace-norm bound for augmented outcome correlations

arXiv:2512.10380v1, Eqs. (16)–(19). The augmentation replaces
each added row or column by a repeated scalar identity effect.
The bipartite bound follows from the local second-moment bounds.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymMeasure25

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
open scoped ComplexOrder Kronecker

variable {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq B]

/-- Identity effects prepended to the local outcome family. -/
def augmentedEffects {J K : Type*} [DecidableEq J] (l : ℕ) (c : ℝ)
    (E : K → Matrix J J ℂ) : (Fin l ⊕ K) → Matrix J J ℂ :=
  Sum.elim (fun _ => (c : ℂ) • 1) E

/-- Equation (16) expressed as a trace against the augmented effects.
For normalized inputs the top-left block is constant. -/
def augmentedProbabilityMatrix (l : ℕ) (μ ν : ℝ)
    (ρ : Matrix (A × B) (A × B) ℂ) (E : X → Matrix A A ℂ) (F : Y → Matrix B B ℂ) :
    Matrix (Fin l ⊕ X) (Fin l ⊕ Y) ℂ :=
  Matrix.of fun i j => ((augmentedEffects l μ E i ⊗ₖ augmentedEffects l ν F j) * ρ).trace

omit [Fintype X] [Fintype Y] in
/-- The augmented matrix factors on a product input. -/
theorem augmentedProbabilityMatrix_product (l : ℕ) (μ ν : ℝ)
    (S : Matrix A A ℂ) (T : Matrix B B ℂ) (E : X → Matrix A A ℂ) (F : Y → Matrix B B ℂ) :
    augmentedProbabilityMatrix l μ ν (S ⊗ₖ T) E F =
      Matrix.vecMulVec (fun i => (augmentedEffects l μ E i * S).trace)
        (fun j => (augmentedEffects l ν F j * T).trace) := by
  ext i j
  simp [augmentedProbabilityMatrix, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Matrix.vecMulVec_apply]

private theorem augmented_sum_normSq {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J]
    (l : ℕ) (μ : ℝ) (E : K → Matrix J J ℂ) (S : Matrix J J ℂ) (hS : S.trace = 1) :
    (∑ i, Complex.normSq ((augmentedEffects l μ E i * S).trace)) =
      (l : ℝ) * μ ^ 2 + ∑ i, Complex.normSq ((E i * S).trace) := by
  simp [Fintype.sum_sum_type, augmentedEffects, Matrix.trace_smul, hS, pow_two]

/-- The trace-norm bound underlying Theorem 1, with the local
symmetric-measurement second-moment estimates of Eq. (19) supplied
as bounds on the two outcome families. -/
theorem traceNorm_of_augmentedProbabilityMatrix_le {D E : ℕ}
    [DecidableEq X] [DecidableEq Y] (l : ℕ) (μ ν boundA boundB : ℝ)
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : IsSeparableMixed ρ)
    (G : X → Matrix (Fin D) (Fin D) ℂ) (H : Y → Matrix (Fin E) (Fin E) ℂ)
    (ha : ∀ S : Matrix (Fin D) (Fin D) ℂ, S.PosSemidef → S.trace = 1 →
      ∑ i, Complex.normSq ((G i * S).trace) ≤ boundA)
    (hb : ∀ T : Matrix (Fin E) (Fin E) ℂ, T.PosSemidef → T.trace = 1 →
      ∑ j, Complex.normSq ((H j * T).trace) ≤ boundB) :
    (augmentedProbabilityMatrix l μ ν ρ G H).traceNorm ≤
      Real.sqrt ((l : ℝ) * μ ^ 2 + boundA) * Real.sqrt ((l : ℝ) * ν ^ 2 + boundB) := by
  obtain ⟨n, w, S, T, hw0, hw, hS, hT, rfl⟩ := hρ
  let M := fun i => augmentedProbabilityMatrix l μ ν (S i ⊗ₖ T i) G H
  have hmix :
      augmentedProbabilityMatrix l μ ν (∑ i, (w i : ℂ) • TensorGate (S i) (T i)) G H =
        ∑ i, (w i : ℂ) • M i := by
    ext i j
    simp [augmentedProbabilityMatrix, M, TensorGate, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.sum_apply]
  rw [hmix]
  let bound := Real.sqrt ((l : ℝ) * μ ^ 2 + boundA) * Real.sqrt ((l : ℝ) * ν ^ 2 + boundB)
  have hpoint (i : Fin n) : (M i).traceNorm ≤ bound := by
    change (augmentedProbabilityMatrix l μ ν (S i ⊗ₖ T i) G H).traceNorm ≤ _
    rw [augmentedProbabilityMatrix_product, traceNorm_vecMulVec, augmented_sum_normSq _ _ _ _ (hS i).2,
      augmented_sum_normSq _ _ _ _ (hT i).2]
    exact mul_le_mul (Real.sqrt_le_sqrt (add_le_add_right (ha _ (hS i).1 (hS i).2) _))
      (Real.sqrt_le_sqrt (add_le_add_right (hb _ (hT i).1 (hT i).2) _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (rectangular_traceNorm_sum_le _ Finset.univ).trans
  calc
    _ ≤ ∑ i, w i * bound := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hpoint i) (hw0 i)
    _ = bound := by rw [← Finset.sum_mul, hw, one_mul]

end QatlibQuantumEntanglement.Papers.SymMeasure25
