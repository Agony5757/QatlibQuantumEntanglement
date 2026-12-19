module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite learning certificates and the Gaussian-parameter counterexample

ArXiv:2311.17548v1. The feature/data counts and reported arithmetic are exact. The kernel
counterexample is independent of the empirical accuracy results.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MlGme23

/-- Real coefficients in the three-qubit Pauli expansion. -/
def pauliFeatureCount : ℕ := 1 + 3 * 3 + 3 * 9 + 27

/-- The expansion and the flattened matrix both have 64 real entries. -/
theorem pauliFeatureCount_eq : pauliFeatureCount = 8 * 8 := by
  norm_num [pauliFeatureCount]

/-- Dimensions removed by the reported traversal search. -/
def removedDimensions : List ℕ := [23, 36, 51, 54, 55, 57, 63]

/-- Seven dimensions are removed, leaving 57. -/
theorem filteredFeatureCount : removedDimensions.length = 7 ∧
    pauliFeatureCount - removedDimensions.length = 57 := by
  norm_num [removedDimensions, pauliFeatureCount]

/-- Equal training and test populations reproduce the total sample size. -/
theorem balanced_sample_total : 2 * (44000 + 11000) = 110000 := by
  norm_num

/-- The reported supervised accuracy gain in percentage points. -/
theorem svm_accuracy_gain : (87.67 : ℝ) - 86.80 = 0.87 := by
  norm_num

/-- The reported semi-supervised gain at sixty labeled points. -/
theorem renewal_accuracy_gain_l60 : (89.72 : ℝ) - 85.47 = 4.25 := by
  norm_num

/-- The three maxima reported for the Renewal method. -/
def renewalMaxima : List ℝ := [86.16, 89.72, 90.52]

/-- The reported maxima have the stated order. -/
theorem renewalMaxima_ordered : (8616 / 100 : ℝ) < (8972 / 100 : ℝ) ∧
    (8972 / 100 : ℝ) < (9052 / 100 : ℝ) := by
  constructor <;> norm_num

/-- The two groups in the illustrative `m=2` Renewal iteration. -/
theorem renewal_group_sizes : 1000 + 1000 = 2000 := by
  norm_num

/-- Quadratic form of a two-sample unit-distance Gaussian Gram matrix. -/
noncomputable def gaussianGramForm (γ x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + 2 * Real.exp (-γ) * x * y

/-- The `(1,-1)` direction exposes the off-diagonal kernel weight. -/
theorem gaussianGramForm_one_neg (γ : ℝ) :
    gaussianGramForm γ 1 (-1) = 2 * (1 - Real.exp (-γ)) := by
  unfold gaussianGramForm
  ring

/-- A negative printed Gaussian parameter makes the Gram form indefinite. -/
theorem negative_gamma_indefinite {γ : ℝ} (hγ : γ < 0) :
    gaussianGramForm γ 1 (-1) < 0 := by
  have hexp : 1 < Real.exp (-γ) := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [gaussianGramForm_one_neg]
  nlinarith

/-- In particular, the reported value `γ=-1.8` is not a positive Gaussian width. -/
theorem reported_gamma_indefinite : gaussianGramForm (-9 / 5) 1 (-1) < 0 := by
  apply negative_gamma_indefinite
  norm_num

/-- Every nonzero Gaussian width gives a positive diagonal entry. -/
theorem gaussian_diagonal_pos (γ : ℝ) : 0 < Real.exp (-γ * 0 ^ 2) := by
  norm_num

end QatlibQuantumEntanglement.Papers.MlGme23
