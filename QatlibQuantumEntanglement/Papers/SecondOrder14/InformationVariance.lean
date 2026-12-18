module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary information variance and second-order coefficient algebra

ArXiv:1403.2543v6, Definition 3.6 and Eq. (3). The finite two-outcome model
makes the nonnegativity and dispersion identities used by the asymptotic
second-order formulas explicit without asserting their limiting statements.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SecondOrder14

/-- Mean of a two-outcome information-spectrum random variable. -/
def binaryMean (p x y : ℝ) : ℝ := p * x + (1 - p) * y

/-- Second moment of a two-outcome information-spectrum random variable. -/
def binarySecondMoment (p x y : ℝ) : ℝ := p * x ^ 2 + (1 - p) * y ^ 2

/-- Quantum information variance specialized to a classical two-outcome spectrum. -/
def binaryVariance (p x y : ℝ) : ℝ := binarySecondMoment p x y - binaryMean p x y ^ 2

/-- The binary variance is the squared gap weighted by the two probabilities. -/
theorem binaryVariance_eq (p x y : ℝ) :
    binaryVariance p x y = p * (1 - p) * (x - y) ^ 2 := by
  unfold binaryVariance binarySecondMoment binaryMean
  ring

/-- Binary information variance is nonnegative for a probability parameter. -/
theorem binaryVariance_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℝ) :
    0 ≤ binaryVariance p x y := by
  rw [binaryVariance_eq]
  exact mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)

/-- Equal information values have zero variance. -/
theorem binaryVariance_self (p x : ℝ) : binaryVariance p x x = 0 := by
  rw [binaryVariance_eq]
  ring

/-- Dispersion `s = sqrt(V)` from Eq. (3), specialized to the binary spectrum. -/
noncomputable def binaryDispersion (p x y : ℝ) : ℝ := Real.sqrt (binaryVariance p x y)

/-- Squaring binary dispersion recovers information variance. -/
theorem binaryDispersion_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℝ) :
    binaryDispersion p x y ^ 2 = binaryVariance p x y := by
  exact Real.sq_sqrt (binaryVariance_nonneg hp0 hp1 x y)

/-- Second-order coefficient for a dispersion and a Gaussian quantile. -/
noncomputable def secondOrderCoefficient (dispersion quantile : ℝ) : ℝ :=
  dispersion * quantile

/-- The squared binary second-order coefficient is variance times squared quantile. -/
theorem secondOrderCoefficient_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y z : ℝ) :
    secondOrderCoefficient (binaryDispersion p x y) z ^ 2 = binaryVariance p x y * z ^ 2 := by
  unfold secondOrderCoefficient
  rw [mul_pow, binaryDispersion_sq hp0 hp1]

/-- Opposite quantile signs give opposite second-order corrections at fixed dispersion. -/
theorem secondOrderCoefficient_neg (dispersion quantile : ℝ) :
    secondOrderCoefficient dispersion (-quantile) = -secondOrderCoefficient dispersion quantile := by
  unfold secondOrderCoefficient
  ring

end QatlibQuantumEntanglement.Papers.SecondOrder14
