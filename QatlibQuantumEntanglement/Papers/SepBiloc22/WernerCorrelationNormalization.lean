module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algebraic normalization checks for the two-source Werner example

Yang and He, arXiv:2201.09481v2, Eq. (1.1), Eq. (2.5) and §III.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SepBiloc22

open scoped Kronecker
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.FullBloch25

/-- The unnormalized grouped correlator in the two-input bilocal test. -/
noncomputable def sumCorrelators (a : Fin 4 → ℝ) : ℝ := a 0 + a 1 + a 2 + a 3

private theorem raw_correlation_bound (a : Fin 4 → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |sumCorrelators a| ≤ 4 := by
  obtain ⟨l₀,u₀⟩ := abs_le.mp (ha 0)
  obtain ⟨l₁,u₁⟩ := abs_le.mp (ha 1)
  obtain ⟨l₂,u₂⟩ := abs_le.mp (ha 2)
  obtain ⟨l₃,u₃⟩ := abs_le.mp (ha 3)
  apply abs_le.mpr
  unfold sumCorrelators
  constructor <;> linarith

/-- With the paper's unnormalized settings, even the algebraic bound for
the sum of radicals is four. Signs within each correlator group may be
absorbed into the four bounded terms. -/
theorem algebraic_score_le (a b : Fin 4 → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    Real.sqrt |sumCorrelators a| + Real.sqrt |sumCorrelators b| ≤ 4 := by
  have hr : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp := Real.sqrt_le_sqrt (raw_correlation_bound a ha)
  have hq := Real.sqrt_le_sqrt (raw_correlation_bound b hb)
  linarith

/-- The numerical optimum printed in §III exceeds the algebraic bound
for any eight bounded correlator terms. -/
theorem printed_optimum_exceeds_bound (a b : Fin 4 → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    Real.sqrt |sumCorrelators a| + Real.sqrt |sumCorrelators b| ≠ 4.0642 := by
  intro h
  have hbound := algebraic_score_le a b ha hb
  rw [h] at hbound
  norm_num at hbound

/-- Eq. (2.5)'s displayed product for unit source visibilities. -/
noncomputable def displayedI (x y : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (x 0 * (∑ j, m 0 j) - x 1 * (∑ j, m 1 j) + x 2 * (∑ j, m 2 j)) *
    (y 0 - y 1 + y 2)

/-- For two actual even Bell sources and Bob's product observable Z ⊗ Z,
the Born score for matching Z on Alice and X on Charlie is zero. The
displayed factorization assigns the same setting tuple the value four. -/
theorem displayedI_counterexample :
    let z : Fin 3 → ℝ := ![0,0,1]
    let x : Fin 3 → ℝ := ![1,0,0]
    let φ := maximallyEntangledProjector (I := Fin 2)
    let born :=
      4 * (((φ ⊗ₖ φ) * ((observable z ⊗ₖ observable z) ⊗ₖ
        (observable z ⊗ₖ observable x))).trace.re)
    born = 0 ∧
      displayedI ![0,0,2] ![2,0,0] (fun i j => if i = 2 ∧ j = 2 then 1 else 0) = 4 := by
  dsimp
  constructor
  · have hz :
        (maximallyEntangledProjector * (observable ![0,0,1] ⊗ₖ observable ![1,0,0])).trace = 0 := by
      norm_num [maximallyEntangledProjector, observable, Matrix.trace, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Qatlib.Foundations.PPTMatrix.OperatorCones.pureState, Matrix.vecMulVec_apply]
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hz, mul_zero]
    norm_num
  · norm_num [displayedI, Fin.sum_univ_three]

end QatlibQuantumEntanglement.Papers.SepBiloc22
