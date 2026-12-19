module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric mean of bipartite concurrences: exact reduced spectra and finite examples

ArXiv:2112.10509v3, Definition 2 and Appendix B. The W-state formula is proved from the two
nonzero reduced probabilities `(n−m)/n` and `m/n`. Finite GHZ/W product comparisons do not prove
the separate asymptotic ratio theorem.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.GeomConc22

/-- Purity of the rank-two `m`-qubit reduction of an `n`-qubit W state. -/
noncomputable def wReducedPurity (n m : ℕ) : ℝ :=
  ((n - m : ℕ) / n : ℝ) ^ 2 + ((m : ℝ) / n) ^ 2

/-- Squared regularized concurrence from the W-state reduced purity. -/
noncomputable def wConcurrenceSq (n m : ℕ) : ℝ :=
  (2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1) * (1 - wReducedPurity n m)

/-- Equation (24), with all binomial dimensions retained explicitly. -/
theorem wConcurrenceSq_formula (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    wConcurrenceSq n m =
      ((m : ℝ) * n - (m : ℝ) ^ 2) * (2 : ℝ) ^ (m + 1) /
        (((2 : ℝ) ^ m - 1) * (n : ℝ) ^ 2) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hp : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hm)
  have hden : (2 : ℝ) ^ m - 1 ≠ 0 := by linarith
  unfold wConcurrenceSq wReducedPurity
  rw [Nat.cast_sub hmn, pow_succ]
  field_simp [hnR, hden]
  ring

/-- The GHZ reduction has two equal nonzero probabilities. -/
theorem ghzReducedPurity : (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = 1 / 2 := by
  norm_num

/-- Squared regularized GHZ concurrence in Eq. (15). -/
theorem ghzConcurrenceSq_formula (m : ℕ) (hm : 0 < m) :
    (2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1) * (1 - 1 / 2 : ℝ) =
      (2 : ℝ) ^ m / (2 * ((2 : ℝ) ^ m - 1)) := by
  have hp : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hm)
  have hden : (2 : ℝ) ^ m - 1 ≠ 0 := by linarith
  field_simp [hden]
  ring

theorem w_concurrence_n3_m1 : wConcurrenceSq 3 1 = 8 / 9 := by
  norm_num [wConcurrenceSq, wReducedPurity]

theorem w_concurrence_n4_m1 : wConcurrenceSq 4 1 = 3 / 4 := by
  norm_num [wConcurrenceSq, wReducedPurity]

theorem w_concurrence_n4_m2 : wConcurrenceSq 4 2 = 2 / 3 := by
  norm_num [wConcurrenceSq, wReducedPurity]

/-- Number of unordered nontrivial bipartitions, including half of the balanced even cut. -/
def bipartitionCount (n : ℕ) : ℕ := 2 ^ (n - 1) - 1

theorem bipartitionCount_examples :
    bipartitionCount 2 = 1 ∧ bipartitionCount 3 = 3 ∧
      bipartitionCount 4 = 7 ∧ bipartitionCount 5 = 15 := by
  norm_num [bipartitionCount]

/-- GBC from a product of `c` bipartite concurrences. -/
noncomputable def gbcFromProduct (c : ℕ) (p : ℝ) : ℝ := p ^ (1 / (c : ℝ))

theorem gbc_zero_of_zero_product {c : ℕ} (hc : 0 < c) : gbcFromProduct c 0 = 0 := by
  unfold gbcFromProduct
  apply Real.zero_rpow
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  positivity

theorem gbc_pos_of_pos_product {c : ℕ} {p : ℝ} (hp : 0 < p) : 0 < gbcFromProduct c p := by
  unfold gbcFromProduct
  exact Real.rpow_pos_of_pos hp _

theorem gbc_ame : gbcFromProduct 3 1 = 1 := by
  norm_num [gbcFromProduct]

theorem gbc_three_same {x : ℝ} (hx : 0 ≤ x) : gbcFromProduct 3 (x * x * x) = x := by
  unfold gbcFromProduct
  rw [show x * x * x = x ^ 3 by ring, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

theorem ghz3_gbc : gbcFromProduct 3 (1 * 1 * 1) = 1 := by
  rw [gbc_three_same (by norm_num)]

theorem w3_gbc : gbcFromProduct 3
    ((2 * Real.sqrt 2 / 3) * (2 * Real.sqrt 2 / 3) * (2 * Real.sqrt 2 / 3)) =
      2 * Real.sqrt 2 / 3 := by
  rw [gbc_three_same (by positivity)]

theorem w3_lt_ghz3 : 2 * Real.sqrt 2 / 3 < 1 := by
  have h : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

/-- GHZ product for four qubits: four unit one-to-three cuts and three balanced cuts. -/
noncomputable def ghz4Product : ℝ := (Real.sqrt (2 / 3)) ^ 3

/-- W product for four qubits; the balanced cuts agree with GHZ. -/
noncomputable def w4Product : ℝ := (Real.sqrt 3 / 2) ^ 4 * ghz4Product

theorem w4Product_factor : w4Product = (9 / 16) * ghz4Product := by
  unfold w4Product
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs4 : (Real.sqrt 3 / 2) ^ 4 = 9 / 16 := by
    rw [div_pow]
    have hs3 : (Real.sqrt 3) ^ 4 = 9 := by nlinarith [hs]
    rw [hs3]
    norm_num
  rw [hs4]

theorem w4Product_lt_ghz4Product : w4Product < ghz4Product := by
  rw [w4Product_factor]
  have hp : 0 < ghz4Product := by
    unfold ghz4Product
    positivity
  nlinarith

end QatlibQuantumEntanglement.Papers.GeomConc22
