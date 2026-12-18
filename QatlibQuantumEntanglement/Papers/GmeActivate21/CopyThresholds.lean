module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# k-copy activatable GME of isotropic GHZ states: thresholds, the Appendix A decomposition and the
# PPT-triangle witness value

ArXiv:2106.01372v2, Eqs. (7), (8), (12), (27), (33)–(38). The thresholds `p^{(k)} = ρ/(2^{N−1} + ρ)`,
`ρ = r^{1/k}`, `r = 2^{N−1} − 1`, are compared with `p^{(1)} = (2^{N−1} − 1)/(2^N − 1)` and
`p_crit = 1/(1 + 2^{N−1})`; for `N = 3`, `p^{(2)} = √3/(4 + √3)` lies strictly between `p_crit = 1/5` and
`p^{(1)} = 3/7`. The weights of the decomposition (27) are non-negative exactly for
`0 ≤ p ≤ (−3 + 4√3)/13`; the paper's range `−1/7 ≤ p ≤ (3 + 4√3)/13` fails at `p = 1/2` (the `Γ₁` weight and
the diagonal term `1 − 2p − 13p²/3` are negative) and the non-negativity range printed for that diagonal term is
shifted. For the PPT triangle, the literal evaluation of `Tr[W₃ PρP]` for (34) gives `3(xy + yz + x/z − 1)`,
which is positive on `(1, y, y)`, contradicting the detection claim below (36); the two-copy value (38) agrees
with the printed polynomial.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GmeActivate21

theorem sqrt_three_pos_alt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem one_lt_sqrt_of_lt {a : ℝ} (h : 1 < a) : 1 < Real.sqrt a := by
  have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h
  rwa [Real.sqrt_one] at hs

theorem one_lt_sqrt_three : 1 < Real.sqrt 3 := one_lt_sqrt_of_lt (by norm_num)

theorem pos_max_iff {x : ℝ} : 0 < max 0 x ↔ 0 < x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]
    constructor <;> intro h' <;> linarith


/-! ### Thresholds (7), (8), (12) -/

/-- Eq. (8): the single-copy GME threshold `(2^{N−1} − 1)/(2^N − 1)` of the isotropic GHZ family. -/
noncomputable def singleCopyThreshold (N : ℕ) : ℝ := (2 ^ (N - 1) - 1) / (2 ^ N - 1)

/-- Eq. (12) in the form `p^{(k)} = ρ/(b + ρ)` with `b = 2^{N−1}` and `ρ = r^{1/k}`, `r = 2^{N−1} − 1`. -/
noncomputable def copyThresholdOf (b ρ : ℝ) : ℝ := ρ / (b + ρ)

/-- The partition-separability threshold `p_crit = 1/(1 + b)` of Appendix B. -/
noncomputable def pcritOf (b : ℝ) : ℝ := 1 / (1 + b)

/-- The two-copy threshold `p^{(2)}(N) = √(2^{N−1} − 1)/(2^{N−1} + √(2^{N−1} − 1))`. -/
noncomputable def twoCopyThreshold (N : ℕ) : ℝ :=
  copyThresholdOf (2 ^ (N - 1)) (Real.sqrt (2 ^ (N - 1) - 1))

theorem singleCopyThreshold_three : singleCopyThreshold 3 = 3 / 7 := by
  norm_num [singleCopyThreshold]

theorem twoCopyThreshold_three : twoCopyThreshold 3 = Real.sqrt 3 / (4 + Real.sqrt 3) := by
  norm_num [twoCopyThreshold, copyThresholdOf]

theorem pcrit_three : pcritOf (2 ^ (3 - 1)) = 1 / 5 := by
  norm_num [pcritOf]

theorem twoCopyThreshold_three_gt_pcrit :
    pcritOf (2 ^ (3 - 1)) < twoCopyThreshold 3 := by
  rw [twoCopyThreshold_three, pcrit_three, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 + Real.sqrt 3)]
  nlinarith [one_lt_sqrt_three]

theorem twoCopyThreshold_three_lt_singleCopy : twoCopyThreshold 3 < singleCopyThreshold 3 := by
  rw [twoCopyThreshold_three, singleCopyThreshold_three,
    div_lt_iff₀ (by positivity : (0 : ℝ) < 4 + Real.sqrt 3)]
  have h : Real.sqrt 3 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  nlinarith

theorem pow_two_pred (N : ℕ) (hN : 2 ≤ N) : (2 : ℝ) ^ N = 2 ^ (N - 1) * 2 := by
  have h : N = (N - 1) + 1 := by omega
  rw [h, pow_succ, Nat.add_sub_cancel]

/-- For `N ≥ 2` the root `ρ = r` (i.e. `k = 1`) reproduces the single-copy threshold. -/
theorem copyThresholdOf_r (N : ℕ) (hN : 2 ≤ N) :
    copyThresholdOf (2 ^ (N - 1)) (2 ^ (N - 1) - 1) = singleCopyThreshold N := by
  unfold copyThresholdOf singleCopyThreshold
  have hp := pow_two_pred N hN
  congr 1
  linarith [hp]

/-- Rewriting of the threshold: `ρ/(b + ρ) < p ↔ ρ/b < p/(1 − p)` for `ρ, b > 0` and `p < 1`. -/
theorem threshold_algebra {p ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hp1 : p < 1) :
    ρ / (b + ρ) < p ↔ ρ / b < p / (1 - p) := by
  have h1 : 0 < b + ρ := by linarith
  have h2 : 0 < 1 - p := by linarith
  rw [div_lt_iff₀ h1, div_lt_iff₀ hb, div_mul_eq_mul_div, lt_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- For `b > 1` and `ρ > 1` the `k`-copy threshold lies strictly above `p_crit`. -/
theorem copyThresholdOf_gt_pcritOf {b ρ : ℝ} (hb : 1 < b) (hρ : 1 < ρ) :
    pcritOf b < copyThresholdOf b ρ := by
  unfold pcritOf copyThresholdOf
  have h1 : 0 < 1 + b := by linarith
  have h2 : 0 < b + ρ := by linarith
  rw [lt_div_iff₀ h2, one_div, inv_mul_eq_div, div_lt_iff₀ h1]
  nlinarith [mul_pos (sub_pos.2 hρ) (by linarith : (0 : ℝ) < b)]

theorem two_le_two_pow_pred (N : ℕ) (hN : 2 ≤ N) : 2 ≤ (2 : ℝ) ^ (N - 1) := by
  have h : (2 : ℕ) ^ (N - 1) = 2 ^ (N - 2) * 2 := by
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
  have h2 : 1 ≤ (2 : ℕ) ^ (N - 2) := Nat.one_le_pow _ _ (by omega)
  have h3 : (2 : ℕ) ≤ (2 : ℕ) ^ (N - 1) := by omega
  exact_mod_cast h3

theorem two_lt_two_pow_pred (N : ℕ) (hN : 3 ≤ N) : 2 < (2 : ℝ) ^ (N - 1) := by
  have h : (2 : ℕ) ^ (N - 1) = 2 ^ (N - 3) * 4 := by
    rw [show N - 1 = (N - 3) + 2 by omega, pow_add]
    norm_num
  have h2 : 1 ≤ (2 : ℕ) ^ (N - 3) := Nat.one_le_pow _ _ (by omega)
  have h3 : (4 : ℕ) ≤ (2 : ℕ) ^ (N - 1) := by omega
  have h4 : (4 : ℝ) ≤ ((2 : ℕ) ^ (N - 1) : ℝ) := by exact_mod_cast h3
  have h5 : ((2 : ℕ) ^ (N - 1) : ℝ) = (2 : ℝ) ^ (N - 1) := by
    norm_num
  exact lt_of_lt_of_le (by norm_num) (h4.trans_eq h5)

/-- The two-copy threshold exceeds `p_crit` for every `N ≥ 3`. -/
theorem twoCopyThreshold_gt_pcrit (N : ℕ) (hN : 3 ≤ N) :
    pcritOf (2 ^ (N - 1)) < twoCopyThreshold N := by
  have h1 := two_le_two_pow_pred N (by omega)
  have h2 := two_lt_two_pow_pred N hN
  have hr : 1 < (2 : ℝ) ^ (N - 1) - 1 := by linarith
  have hs : 1 < Real.sqrt (2 ^ (N - 1) - 1) := one_lt_sqrt_of_lt hr
  exact copyThresholdOf_gt_pcritOf (lt_of_lt_of_le (by norm_num) h1) hs

/-! ### Eq. (7): the GM concurrence at `N = 3` -/

/-- Eq. (7) at `N = 3`: `C_GM > 0` exactly above the single-copy threshold `3/7`. -/
theorem gmConcurrence_positive_iff_N3 (p : ℝ) :
    0 < max 0 (p - (1 - p) * (1 - 1 / 4)) ↔ 3 / 7 < p := by
  rw [pos_max_iff]
  constructor <;> intro h <;> nlinarith

/-! ### Appendix A: the weights of the decomposition (27) -/

theorem gamma1_weight_nonneg_iff {p : ℝ} (hp : 0 ≤ p) : 0 ≤ p * (3 - 7 * p) ↔ p ≤ 3 / 7 := by
  constructor
  · intro h
    rcases lt_or_ge (3 / 7) p with hgt | hle
    · exfalso
      have hn : 3 - 7 * p < 0 := by nlinarith
      have hpp : 0 < p := by linarith
      have hneg : p * (3 - 7 * p) < 0 := mul_neg_of_pos_of_neg hpp hn
      linarith
    · exact hle
  · intro h
    exact mul_nonneg hp (by nlinarith)

/-- At `p = 1/2` the `Γ₁` weight of (27) is negative. -/
theorem gamma1_half_negative : (1 / 2 : ℝ) * (3 - 7 * (1 / 2)) = -1 / 4 := by
  norm_num

theorem paperRange_upper_gt_half : (1 / 2 : ℝ) ≤ (3 + 4 * Real.sqrt 3) / 13 := by
  have h : ((7 : ℝ) / 8) ^ 2 ≤ 3 := by norm_num
  have hs : (7 : ℝ) / 8 ≤ Real.sqrt 3 := (Real.le_sqrt' (by norm_num)).2 h
  nlinarith

theorem paperRange_lower_le_half : (-1 / 7 : ℝ) ≤ 1 / 2 := by norm_num

theorem diag1_eq (p : ℝ) : 1 - (10 / 3) * p + (7 / 3) * p ^ 2 = (7 / 3) * (p - 3 / 7) * (p - 1) := by
  ring

theorem diag1_nonneg_iff (p : ℝ) : 0 ≤ 1 - (10 / 3) * p + (7 / 3) * p ^ 2 ↔ (p ≤ 3 / 7 ∨ 1 ≤ p) := by
  rw [diag1_eq]
  constructor
  · intro h
    rcases lt_or_ge (3 / 7) p with h1 | h1
    · rcases lt_or_ge p 1 with h2 | h2
      · exfalso
        have h3 : 0 < (p - 3 / 7) * (1 - p) :=
          mul_pos (sub_pos.2 h1) (sub_pos.2 (by linarith))
        nlinarith
      · exact Or.inr h2
    · exact Or.inl h1
  · rintro (h | h)
    · have h1 : p - 3 / 7 ≤ 0 := sub_nonpos.2 h
      have h2 : p - 1 ≤ 0 := by linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
    · have h1 : 0 ≤ p - 3 / 7 := by linarith
      have h2 : 0 ≤ p - 1 := sub_nonneg.2 h
      nlinarith [mul_nonneg h1 h2]

theorem diag2_eq (p : ℝ) :
    1 - 2 * p - (13 / 3) * p ^ 2
      = -(13 / 3) * (p - (-3 - 4 * Real.sqrt 3) / 13) * (p - (-3 + 4 * Real.sqrt 3) / 13) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

theorem mul_nonpos_iff_of_lt {a r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    (a - r₁) * (a - r₂) ≤ 0 ↔ r₁ ≤ a ∧ a ≤ r₂ := by
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      linarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (sub_nonpos.2 h2)

theorem diag2_roots_lt :
    (-3 - 4 * Real.sqrt 3 : ℝ) / 13 < (-3 + 4 * Real.sqrt 3) / 13 := by
  nlinarith [sqrt_three_pos_alt]

/-- The diagonal term `1 − 2p − 13p²/3` is non-negative exactly between its roots
`(−3 ∓ 4√3)/13`, not on the printed interval `[(3 − 4√3)/13, (3 + 4√3)/13]`. -/
theorem diag2_nonneg_iff (p : ℝ) :
    0 ≤ 1 - 2 * p - (13 / 3) * p ^ 2
      ↔ (-3 - 4 * Real.sqrt 3) / 13 ≤ p ∧ p ≤ (-3 + 4 * Real.sqrt 3) / 13 := by
  rw [diag2_eq]
  constructor
  · intro h
    have hX : (p - (-3 - 4 * Real.sqrt 3) / 13) * (p - (-3 + 4 * Real.sqrt 3) / 13) ≤ 0 := by
      nlinarith
    exact (mul_nonpos_iff_of_lt diag2_roots_lt).mp hX
  · intro h
    have hX := (mul_nonpos_iff_of_lt diag2_roots_lt).mpr h
    nlinarith

theorem diag2_half_negative : ¬ (0 ≤ 1 - 2 * (1 / 2 : ℝ) - (13 / 3) * (1 / 2) ^ 2) := by
  norm_num

theorem half_in_printedRange_diag2 :
    (3 - 4 * Real.sqrt 3 : ℝ) / 13 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (3 + 4 * Real.sqrt 3) / 13 := by
  refine ⟨?_, paperRange_upper_gt_half⟩
  nlinarith [sqrt_three_pos_alt]

theorem diag3_pos (p : ℝ) : 0 < 1 - 6 * p + (31 / 3) * p ^ 2 := by
  nlinarith [sq_nonneg (p - 9 / 31)]

/-- The decomposition (27) is a convex biseparable decomposition for `0 ≤ p ≤ (−3 + 4√3)/13`. -/
theorem decomposition_valid {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ (-3 + 4 * Real.sqrt 3) / 13) :
    0 ≤ p * (3 - 7 * p) ∧ 0 ≤ p * (1 - p) ∧ 0 ≤ 1 - (10 / 3) * p + (7 / 3) * p ^ 2
      ∧ 0 ≤ 1 - 2 * p - (13 / 3) * p ^ 2 := by
  have hupper : (-3 + 4 * Real.sqrt 3 : ℝ) / 13 < 3 / 7 := by
    have hs : Real.sqrt 3 < 15 / 7 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    nlinarith
  refine ⟨(gamma1_weight_nonneg_iff hp0).2 (by linarith), mul_nonneg hp0 (by linarith),
    (diag1_nonneg_iff p).2 (Or.inl (by linarith)), (diag2_nonneg_iff p).2 ⟨by linarith, hp1⟩⟩

/-- The paper's claimed range `−1/7 ≤ p ≤ (3 + 4√3)/13` contains `p = 1/2`, where the `Γ₁` weight
and the diagonal term `1 − 2p − 13p²/3` of (27) are negative. -/
theorem claimedRange_counterexample :
    (-1 / 7 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (3 + 4 * Real.sqrt 3) / 13
      ∧ (1 / 2 : ℝ) * (3 - 7 * (1 / 2)) < 0
      ∧ ¬ (0 ≤ 1 - 2 * (1 / 2 : ℝ) - (13 / 3) * (1 / 2) ^ 2)
      ∧ ((3 - 4 * Real.sqrt 3 : ℝ) / 13 ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (3 + 4 * Real.sqrt 3) / 13) := by
  refine ⟨paperRange_lower_le_half, paperRange_upper_gt_half, ?_, diag2_half_negative,
    half_in_printedRange_diag2⟩
  rw [gamma1_half_negative]
  norm_num

/-- The lower end `−1/7` of the claimed range also fails: `p(1 − p) < 0` at `p = −1/14`. -/
theorem claimedRange_negative_counterexample :
    (-1 / 7 : ℝ) ≤ -1 / 14 ∧ (-1 / 14 : ℝ) * (1 - (-1 / 14)) < 0 := by
  constructor
  · norm_num
  · norm_num

/-! ### Appendix C: the PPT-triangle witness value -/

/-- Cyclic and anticyclic index pairs of (33). -/
def cyc : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]

def anti : List (Fin 3 × Fin 3) := [(0, 2), (1, 0), (2, 1)]

/-- The diagonal projector terms of the witness (35). -/
def DIAG : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 1), (1, 1, 2), (1, 2, 2),
    (2, 0, 0), (2, 1, 2), (2, 2, 0), (2, 2, 2)]

/-- The off-diagonal pairs `|a⟩⟨b| + |b⟩⟨a|` of the witness (35). -/
def OFF : List ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) :=
  [((0, 0, 0), (1, 1, 1)), ((0, 0, 0), (2, 2, 2)), ((1, 1, 1), (2, 2, 2))]

/-- Unnormalised matrix element `⟨ab|ρ^{PPT}_{XY}(p)|cd⟩` of (33) with `1/N_p` dropped. -/
noncomputable def pairEntry (p : ℝ) (a b c d : Fin 3) : ℝ :=
  (if a = b ∧ c = d then 1 else 0)
    + (if (a, b) ∈ cyc ∧ a = c ∧ b = d then p else 0)
    + (if (a, b) ∈ anti ∧ a = c ∧ b = d then 1 / p else 0)

/-- Projection of `ρ_{A2A3}(x) ⊗ ρ_{B1B3}(y) ⊗ ρ_{C1C2}(z)` onto `|ii⟩_{B1C1}|jj⟩_{A2C2}|kk⟩_{A3B3}`
(Eq. (34) read literally), as the matrix element between `(i, j, k)` and `(i', j', k')`. -/
noncomputable def proj3 (x y z : ℝ) (s t : Fin 3 × Fin 3 × Fin 3) : ℝ :=
  pairEntry x s.2.1 s.2.2 t.2.1 t.2.2 * pairEntry y s.1 s.2.2 t.1 t.2.2
    * pairEntry z s.1 s.2.1 t.1 t.2.1

/-- Projection of the two-factor state (37) `ρ_{A2A3}(x) ⊗ ρ_{B1B3}(y)`. -/
noncomputable def proj2 (x y : ℝ) (s t : Fin 3 × Fin 3 × Fin 3) : ℝ :=
  pairEntry x s.2.1 s.2.2 t.2.1 t.2.2 * pairEntry y s.1 s.2.2 t.1 t.2.2

/-- `Tr[W₃ PρP]` with `1/(N_xN_yN_z)` dropped. -/
noncomputable def witness3 (x y z : ℝ) : ℝ :=
  (DIAG.map (fun s => proj3 x y z s s)).sum
    - (OFF.map (fun q => proj3 x y z q.1 q.2 + proj3 x y z q.2 q.1)).sum

/-- `Tr[W₃ PρP]` for (37) with `1/(N_xN_y)` dropped. -/
noncomputable def witness2 (x y : ℝ) : ℝ :=
  (DIAG.map (fun s => proj2 x y s s)).sum
    - (OFF.map (fun q => proj2 x y q.1 q.2 + proj2 x y q.2 q.1)).sum

/-- Literal evaluation of (36): `3(xy + yz + x/z − 1)`. -/
theorem witness3_eq (x y z : ℝ) : witness3 x y z = 3 * (x * y + y * z + x / z - 1) := by
  simp [witness3, proj3, pairEntry, DIAG, OFF, cyc, anti]
  ring

/-- Literal evaluation of (38): `3(x + y + xy − 1)`, agreeing with the printed polynomial. -/
theorem witness2_eq (x y : ℝ) : witness2 x y = 3 * (x + y + x * y - 1) := by
  simp [witness2, proj2, pairEntry, DIAG, OFF, cyc, anti]
  ring

theorem witness3_one_third : witness3 1 (1 / 3) (1 / 3) = 22 / 3 := by
  rw [witness3_eq]
  ring

/-- The printed polynomial of (36), `xy + z/x + yz − 1`, at `(1, 1/3, 1/3)`. -/
theorem printed36_one_third : (1 : ℝ) * (1 / 3) + (1 / 3) / 1 + (1 / 3) * (1 / 3) - 1 = -2 / 9 := by
  norm_num

/-- On the family `(1, y, y)` the literal witness value is strictly positive for every `y > 0`, so the
claim that (36) detects GME for `0 < y < √2 − 1` fails under the orientation (34). -/
theorem witness3_one_y_y_pos {y : ℝ} (hy : 0 < y) : 0 < witness3 1 y y := by
  rw [witness3_eq]
  have h : 0 ≤ (y - 1) ^ 2 / y := div_nonneg (sq_nonneg _) hy.le
  have h' : (y - 1) ^ 2 / y = y - 2 + 1 / y := by
    field_simp [ne_of_gt hy]
    ring
  rw [h'] at h
  nlinarith [sq_pos_of_pos hy]

theorem witness2_one_third : witness2 (1 / 3) (1 / 3) = -2 / 3 := by
  rw [witness2_eq]
  ring

/-! ### Eq. (33): the partial-transpose blocks -/

theorem am_gm {p : ℝ} (hp : 0 < p) : 2 ≤ p + 1 / p := by
  have h : 0 ≤ (p - 1) ^ 2 / p := div_nonneg (sq_nonneg _) hp.le
  have h' : (p - 1) ^ 2 / p = p - 2 + 1 / p := by
    field_simp [ne_of_gt hp]
    ring
  rw [h'] at h
  linarith

/-- Each `2 × 2` block `[[p, 1], [1, 1/p]]` of the partial transpose of (33) is a positive multiple of a
rank-one projection: determinant `0` and trace `p + 1/p > 0`. -/
theorem ptBlock_det {p : ℝ} (hp : p ≠ 0) : p * (1 / p) - 1 * 1 = 0 := by
  rw [mul_one_div, div_self hp]
  ring

theorem ptBlock_trace_pos {p : ℝ} (hp : 0 < p) : 0 < p + 1 / p := by positivity

/-- `N_p = 3(1 + p + 1/p) > 1`. -/
theorem normConst_gt_one {p : ℝ} (hp : 0 < p) : 1 < 3 * (1 + p + 1 / p) := by
  have h := am_gm hp
  linarith

/-- The printed eigenvalue magnitudes `N_p` and `N_p (p + 1/p)` differ from the normalised values
`1/N_p` and `(p + 1/p)/N_p` of the state `ρ^{PPT}_{XY}(p) = (1/N_p)[…]`. -/
theorem printedEigen_ne_actual {p : ℝ} (hp : 0 < p) :
    3 * (1 + p + 1 / p) * (p + 1 / p) ≠ (p + 1 / p) / (3 * (1 + p + 1 / p)) := by
  have hN := normConst_gt_one hp
  have hx : 0 < p + 1 / p := ptBlock_trace_pos hp
  have hNpos : (0 : ℝ) < 3 * (1 + p + 1 / p) := by linarith
  intro h
  rw [eq_div_iff (ne_of_gt hNpos)] at h
  have hN2 : (1 : ℝ) < (3 * (1 + p + 1 / p)) ^ 2 := by nlinarith
  nlinarith [mul_pos hx (sub_pos.2 hN2)]

end QatlibQuantumEntanglement.Papers.GmeActivate21
