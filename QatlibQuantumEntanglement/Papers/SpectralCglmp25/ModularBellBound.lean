module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The finite modular CGLMP local bound

The deterministic form of the CGLMP expression in Eq. (1) of the
supplement to arXiv:2506.20796v3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpectralCglmp25

/-- Residues for the four cyclic events, including the offset of
the second positive event in supplemental Eq. (1). -/
def penalty (d a₁ a₂ b₁ b₂ : ℤ) : ℤ :=
  (a₁ - b₁) % d + (b₁ - a₂ - 1) % d + (a₂ - b₂) % d + (b₂ - a₁) % d

/-- The cyclic residual sum is at least one full cycle minus one. -/
theorem penalty_ge (d a₁ a₂ b₁ b₂ : ℤ) (hd : 0 < d) :
    d - 1 ≤ penalty d a₁ a₂ b₁ b₂ := by
  have residue (i : ℤ) : i % d ≡ i [ZMOD d] := Int.mod_modEq _ _
  have h := (((residue (a₁ - b₁)).add (residue (b₁ - a₂ - 1))).add
    (residue (a₂ - b₂))).add (residue (b₂ - a₁))
  have he : (a₁ - b₁) + (b₁ - a₂ - 1) + (a₂ - b₂) + (b₂ - a₁) = -1 := by ring
  change penalty d a₁ a₂ b₁ b₂ ≡ _ [ZMOD d] at h
  rw [he] at h
  have hr : (-1 : ℤ) % d = d - 1 := by
    rw [show (-1 : ℤ) = d - 1 - d from by ring, Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  by_contra! hlt
  have hn : 0 ≤ penalty d a₁ a₂ b₁ b₂ := by
    unfold penalty
    exact add_nonneg (add_nonneg (add_nonneg (Int.emod_nonneg _ hd.ne')
      (Int.emod_nonneg _ hd.ne')) (Int.emod_nonneg _ hd.ne')) (Int.emod_nonneg _ hd.ne')
  have hm : penalty d a₁ a₂ b₁ b₂ % d = (-1 : ℤ) % d := h
  rw [Int.emod_eq_of_lt hn (by omega), hr] at hm
  omega

/-- The coefficient of shift k in the supplemental CGLMP sum. -/
noncomputable def weight (d k : ℤ) : ℝ := 1 - 2 * (k : ℝ) / ((d : ℝ) - 1)

/-- The positive and negative event sum for a single oriented residue,
with the negative term indexed by the reflected shift. -/
noncomputable def residueEventScore (d r : ℤ) : ℝ :=
  (∑ k ∈ Finset.Ico 0 (d / 2), if k = r then weight d k else 0) -
    ∑ k ∈ Finset.Ico 0 (d / 2), if k = d - 1 - r then weight d k else 0

/-- The actual signed event sum gives the affine coefficient of its
residue, including the zero weight at the odd-dimensional midpoint. -/
theorem residueEventScore_eq_weight (d r : ℤ) (hd : 2 ≤ d) (hr : 0 ≤ r) (hrt : r < d) :
    residueEventScore d r = weight d r := by
  classical
  have hden : (d : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast (show 0 < d - 1 by omega))
  have hreflect : -weight d (d - 1 - r) = weight d r := by
    unfold weight
    push_cast
    field_simp
    ring
  rw [residueEventScore, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]
  by_cases hpos : r < d / 2
  · have hn : ¬ (0 ≤ d - 1 - r ∧ d - 1 - r < d / 2) := by omega
    simp only [ite_eq_left (show 0 ≤ r ∧ r < d / 2 from ⟨hr, hpos⟩), ite_eq_right hn, sub_zero]
  · by_cases hneg : d - 1 - r < d / 2
    · have hnn : 0 ≤ d - 1 - r := by omega
      have hn : ¬ (0 ≤ r ∧ r < d / 2) := fun h => hpos h.2
      simpa only [ite_eq_right hn, ite_eq_left (show 0 ≤ d - 1 - r ∧ d - 1 - r < d / 2 from ⟨hnn, hneg⟩), zero_sub] using hreflect
    · have hmid : 2 * r = d - 1 := by omega
      have hmid' : 2 * (r : ℝ) = (d : ℝ) - 1 := by exact_mod_cast hmid
      simp [hpos, hneg, weight, hmid', div_self hden]

/-- The score of the four affine residue weights in a deterministic
strategy. Each oriented event contributes the affine weight of its residue. -/
noncomputable def score (d a₁ a₂ b₁ b₂ : ℤ) : ℝ :=
  4 - 2 * (penalty d a₁ a₂ b₁ b₂ : ℝ) / ((d : ℝ) - 1)

/-- The four pairs of positive and negative events in the
deterministic version of supplemental Eq. (1) equal the affine score. -/
theorem event_value_eq_score (d a₁ a₂ b₁ b₂ : ℤ) (hd : 2 ≤ d) :
    residueEventScore d ((a₁ - b₁) % d) + residueEventScore d ((b₁ - a₂ - 1) % d) +
      residueEventScore d ((a₂ - b₂) % d) + residueEventScore d ((b₂ - a₁) % d) =
      score d a₁ a₂ b₁ b₂ := by
  have h (r : ℤ) := residueEventScore_eq_weight d (r % d) hd
    (Int.emod_nonneg r (by omega)) (Int.emod_lt_of_pos r (by omega))
  have hden : (d : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast (show 0 < d - 1 by omega))
  simp only [h, weight, score, penalty, Int.cast_add]
  field_simp
  ring

/-- The modular affine expression has the local upper bound two for
every output dimension and all deterministic assignments. -/
theorem deterministic_bound (d a₁ a₂ b₁ b₂ : ℤ) (hd : 2 ≤ d) :
    score d a₁ a₂ b₁ b₂ ≤ 2 := by
  have h0 : (0 : ℝ) < (d : ℝ) - 1 := by exact_mod_cast (show 0 < d - 1 by omega)
  have h : (d : ℝ) - 1 ≤ (penalty d a₁ a₂ b₁ b₂ : ℝ) := by
    exact_mod_cast penalty_ge d a₁ a₂ b₁ b₂ (by omega)
  have hdiv : 2 ≤ 2 * (penalty d a₁ a₂ b₁ b₂ : ℝ) / ((d : ℝ) - 1) :=
    (le_div_iff₀ h0).2 (by linarith)
  unfold score
  linarith

/-- The all-zero outcome strategy attains the local bound in every
permitted dimension. -/
theorem deterministic_attained (d : ℤ) (hd : 2 ≤ d) : score d 0 0 0 0 = 2 := by
  have hr : (-1 : ℤ) % d = d - 1 := by
    rw [show (-1 : ℤ) = d - 1 - d from by ring, Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h0 : (0 : ℝ) < (d : ℝ) - 1 := by exact_mod_cast (show 0 < d - 1 by omega)
  simp only [score, penalty, sub_self, zero_sub, Int.zero_emod, zero_add, add_zero, hr, Int.cast_sub,
    Int.cast_one, mul_div_assoc, div_self h0.ne', mul_one]
  norm_num

/-- A convex mixture of deterministic strategies obeys the same
local upper bound for every finite hidden-variable set. -/
theorem local_mixture_bound {H : Type*} [Fintype H] (w : H → ℝ)
    (hw : ∀ h, 0 ≤ w h) (ht : ∑ h, w h = 1) (d : ℤ) (hd : 2 ≤ d)
    (a₁ a₂ b₁ b₂ : H → ℤ) :
    (∑ h, w h * score d (a₁ h) (a₂ h) (b₁ h) (b₂ h)) ≤ 2 := by
  calc
    _ ≤ ∑ h, w h * 2 :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (deterministic_bound _ _ _ _ _ hd) (hw h)
    _ = 2 := by rw [← Finset.sum_mul, ht, one_mul]

end QatlibQuantumEntanglement.Papers.SpectralCglmp25
