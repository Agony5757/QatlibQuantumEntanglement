module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential unsharp measurements: roots, recurrences and threshold algebra

ArXiv:2208.08435v1, Eqs. (7)–(9) and (15)–(17). Writing `a=√(1+λ)/...` in the normalized form
`a²+b²=1`, `λ=2ab`, the displayed Lüders square root is verified as an explicit `2×2` matrix
whose square is `(I±λσx)/2`. The attenuation and recycling factors are defined with their
one-step recurrences. The three threshold brackets and the printed sharpness prefactors are
checked algebraically; the general Vandermonde summation behind the full hierarchy and the
operator-level post-measurement state remain open.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SeqDetectGme22

/-- Pauli `σx` on one qubit. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]

/-- The unsharp effect `(I+sλσx)/2`, with `s=±1`. -/
noncomputable def unsharpEffect (lambda s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, s * lambda / 2], ![s * lambda / 2, 1 / 2]]

/-- The candidate Lüders root `(aI+sbσx)/√2`. -/
noncomputable def luedersRoot (a b s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • ![![a, s * b], ![s * b, a]]

/-- The candidate really squares to the unsharp effect when `a²+b²=1` and `λ=2ab`. -/
theorem luedersRoot_sq (a b s : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hs : s ^ 2 = 1) :
    luedersRoot a b s * luedersRoot a b s = unsharpEffect (2 * a * b) s := by
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : a * s * b * Real.sqrt 2 ^ 2 = a * s * b * 2 := by rw [hsqrt2]
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;>
    norm_num [luedersRoot, unsharpEffect, pauliX, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;> nlinarith [hsqrt2, hab, hs, hprod]

/-- With `0≤b≤a`, the eigenvalue square roots are `a+b` and `a−b`. -/
theorem eigenvalue_sqrts (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (hab : a ^ 2 + b ^ 2 = 1) :
    Real.sqrt (1 + 2 * a * b) = a + b ∧ Real.sqrt (1 - 2 * a * b) = a - b := by
  have ha : 0 ≤ a := le_trans hb hba
  constructor
  · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ a + b)]
    congr 1
    nlinarith
  · rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ a - b)]
    congr 1
    nlinarith

/-- Coefficient form of the square-root identity (7). -/
theorem printed_root_coefficients (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hab : a ^ 2 + b ^ 2 = 1) :
    (Real.sqrt (1 + 2 * a * b) + Real.sqrt (1 - 2 * a * b)) / (2 * Real.sqrt 2) =
      a / Real.sqrt 2 ∧
    (Real.sqrt (1 + 2 * a * b) - Real.sqrt (1 - 2 * a * b)) / (2 * Real.sqrt 2) =
      b / Real.sqrt 2 := by
  rw [(eigenvalue_sqrts a b hb hba hab).1, (eigenvalue_sqrts a b hb hba hab).2]
  constructor <;> ring

/-- Attenuation `2^(−N0)` of the all-`σx` correlator after one recycled measurement round. -/
noncomputable def s1Attenuation (n0 : ℕ) : ℝ := (1 / 2 : ℝ) ^ n0

theorem s1Attenuation_step (n0 : ℕ) (value : ℝ) :
    s1Attenuation n0 * value = value / 2 ^ n0 := by
  unfold s1Attenuation
  rw [div_pow, one_pow]
  ring

/-- The factor `(1+Λ)/2`, where `Λ=√(1−λ²)`, multiplying recycled correlators. -/
noncomputable def recyclingFactor (lambda : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - lambda ^ 2)) / 2

theorem recyclingFactor_sq_identity {lambda : ℝ} (_hl : lambda ^ 2 ≤ 1) :
    lambda ^ 2 + (Real.sqrt (1 - lambda ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem recyclingFactor_nonneg (lambda : ℝ) : 0 ≤ recyclingFactor lambda := by
  unfold recyclingFactor
  positivity

theorem recyclingFactor_le_one {lambda : ℝ} (_hl : lambda ^ 2 ≤ 1) :
    recyclingFactor lambda ≤ 1 := by
  unfold recyclingFactor
  have hs : Real.sqrt (1 - lambda ^ 2) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (show 1 - lambda ^ 2 ≤ (1 : ℝ) by linarith [sq_nonneg lambda])
    simpa using h
  linarith

/-- One-step product recurrence `Q_(k+1)=Q_k(1+Λ_k)/2`. -/
theorem recyclingProduct_step (q lambda : ℝ) :
    q * recyclingFactor lambda = q * (1 + Real.sqrt (1 - lambda ^ 2)) / 2 := by
  unfold recyclingFactor
  ring

/-- Algebraic expansion of the witness expectation (8) from its two projective factors. -/
theorem witness_expansion (n0 : ℕ) (lambda s1 correlations : ℝ) :
    3 - 2 * ((1 + lambda ^ n0 * s1) / 2 + correlations) =
      (2 - 2 * correlations) - lambda ^ n0 * s1 := by ring

/-- Threshold bracket: `2^(N−1)−1` minus the weighted correlator sum. -/
noncomputable def thresholdBracket (n : ℕ) (weightedSum : ℝ) : ℝ := 2 ^ (n - 1) - 1 - weightedSum

/-- The `N0=N` bracket uses the even part of `(1±Q)^N`. -/
noncomputable def fullRecyclingBracket (n : ℕ) (q : ℝ) : ℝ :=
  2 ^ (n - 1) - ((1 + q) ^ n + (1 - q) ^ n) / 2

/-- The `N0=N` weighted sum is the even part minus its zero-order term. -/
theorem fullRecyclingBracket_eq (n : ℕ) (q : ℝ) :
    fullRecyclingBracket n q = thresholdBracket n (((1 + q) ^ n + (1 - q) ^ n) / 2 - 1) := by
  unfold fullRecyclingBracket thresholdBracket
  ring

/-- The `N=3,N0=2` weighted sum is `Q²+2Q`. -/
theorem n3n2_bracket (q : ℝ) :
    thresholdBracket 3 (q ^ 2 + 2 * q) = 3 - q ^ 2 - 2 * q := by
  unfold thresholdBracket
  norm_num
  ring

/-- The `N=4,N0=4` bracket is the displayed even-binomial expression. -/
theorem n4_full_bracket (q : ℝ) :
    fullRecyclingBracket 4 q = 8 - ((1 + q) ^ 4 + (1 - q) ^ 4) / 2 := by
  unfold fullRecyclingBracket
  norm_num

/-- Printed sharpness (15), for `k≥2`; `Q₁=1` and `λ₁` is the independent positive input. -/
noncomputable def sharpnessN0One (epsilon : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (1 + epsilon) * 2 ^ (k - 1) * (1 - q)

/-- Printed sharpness power (16), `λ_k^N`. -/
noncomputable def sharpnessFullPower (epsilon : ℝ) (n k : ℕ) (q : ℝ) : ℝ :=
  (1 + epsilon) * 2 ^ (n * (k - 1) + 1) *
    (1 - ((1 + q) / 2) ^ n - ((1 - q) / 2) ^ n)

/-- Printed squared sharpness (17), `λ_k²` for `N=3,N0=2`. -/
noncomputable def sharpnessN3N2Sq (epsilon : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  (1 + epsilon) * 2 ^ (2 * k - 3) * (3 - q ^ 2 - 2 * q)

/-- The two equivalent prefactors of (17), with `k=m+2≥2`. -/
theorem sharpnessN3N2_prefactor (epsilon q : ℝ) (m : ℕ) :
    sharpnessN3N2Sq epsilon (m + 2) q =
      (1 + epsilon) * (4 ^ (m + 2 - 1) / 2) * (3 - q ^ 2 - 2 * q) := by
  unfold sharpnessN3N2Sq
  rw [show 2 * (m + 2) - 3 = 2 * m + 1 by omega, show m + 2 - 1 = m + 1 by omega,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]
  ring

/-- Even-binomial sums excluding the zero order, as used in Theorem 1. -/
def evenChooseSum (n : ℕ) : ℕ :=
  ∑ theta ∈ Finset.range (n / 2 + 1), if theta = 0 then 0 else n.choose (2 * theta)

/-- Finite spot checks `N=2,…,7` of `Σθ C(N,2θ)=2^(N−1)−1`. -/
theorem evenChooseSum_spot_checks :
    evenChooseSum 2 = 1 ∧ evenChooseSum 3 = 3 ∧ evenChooseSum 4 = 7 ∧
      evenChooseSum 5 = 15 ∧ evenChooseSum 6 = 31 ∧ evenChooseSum 7 = 63 := by
  norm_num [evenChooseSum, Finset.sum_range_succ, Nat.choose]

end QatlibQuantumEntanglement.Papers.SeqDetectGme22
