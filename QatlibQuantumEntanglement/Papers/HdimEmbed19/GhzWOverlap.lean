module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal squared overlap between GHZ and the W class, and the ψ₆/ψ₇ table entry

ArXiv:1901.08847v2, Appendix (Eq. (33) and the `N ≥ 4` reduction) and Table 1 with its explanatory text.
The three-qubit upper bound `(1/2)(1 + x/(1+x²)·sin 2α₁·sin 2α₃)` is at most `3/4` and attains `3/4` at
`x = 1`, `α₁ = α₃ = π/4`. The three-party square identity that closes the `N ≥ 4` chain equals one, so
that chain yields `λ = 1/2`. For Table 1 the explicit SLOCC image
`(|0⟩ + ε|1⟩)|00⟩ + |0⟩|11⟩` of `ψ₆` has squared overlap `4/(3(2+ε²))` with `ψ₇`, at most `2/3`. This
one-parameter family does not reach the stated supremum `λ = 1`; the table and the text agree on `λ = 1`
for the `ψ₆`-orbit and `3/4` for the `ψ₇`-orbit, and the supremum is taken over the whole orbit.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HdimEmbed19

/-! ### Eq. (33): the three-qubit bound -/

/-- Eq. (33): the three-qubit upper bound on the squared GHZ–W-class overlap. -/
noncomputable def lambda3Upper (x α₁ α₃ : ℝ) : ℝ :=
  (1 / 2) * (1 + x / (1 + x ^ 2) * Real.sin (2 * α₁) * Real.sin (2 * α₃))

theorem abs_sin_le_one (t : ℝ) : |Real.sin t| ≤ 1 :=
  abs_le.2 ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩

theorem abs_x_div_one_add_sq_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity),
    div_le_iff₀ (show (0 : ℝ) < 1 + x ^ 2 by positivity)]
  have h : (|x| - 1) ^ 2 ≥ 0 := sq_nonneg _
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

theorem lambda3Upper_le_three_quarters (x α₁ α₃ : ℝ) : lambda3Upper x α₁ α₃ ≤ 3 / 4 := by
  have h := abs_x_div_one_add_sq_le_half x
  have h1 := abs_sin_le_one (2 * α₁)
  have h2 := abs_sin_le_one (2 * α₃)
  have h01 : (0 : ℝ) ≤ 1 / 2 * 1 := by norm_num
  have hprod : |x / (1 + x ^ 2)| * |Real.sin (2 * α₁)| * |Real.sin (2 * α₃)| ≤ 1 / 2 * 1 * 1 :=
    mul_le_mul (mul_le_mul h h1 (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) h01
  have habs : |x / (1 + x ^ 2) * Real.sin (2 * α₁) * Real.sin (2 * α₃)|
      = |x / (1 + x ^ 2)| * |Real.sin (2 * α₁)| * |Real.sin (2 * α₃)| := by
    rw [abs_mul, abs_mul]
  have hle : x / (1 + x ^ 2) * Real.sin (2 * α₁) * Real.sin (2 * α₃) ≤ 1 / 2 := by
    have hself := le_abs_self (x / (1 + x ^ 2) * Real.sin (2 * α₁) * Real.sin (2 * α₃))
    rw [habs] at hself
    linarith
  unfold lambda3Upper
  linarith

/-- The bound is attained at `x = 1`, `α₁ = α₃ = π/4`. -/
theorem lambda3Upper_attained : lambda3Upper 1 (Real.pi / 4) (Real.pi / 4) = 3 / 4 := by
  unfold lambda3Upper
  rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-! ### The `N ≥ 4` chain: three-party square identity -/

/-- Expansion of `(c₁ + s₁)(c₂ + s₂)(c₃ + s₃)` with `c_j + s_j = 1`: the sum in the last line of the
`N ≥ 4` reduction equals one, so that line gives `λ = 1/2`. -/
theorem threePartySquareIdentity (c₁ c₂ c₃ s₁ s₂ s₃ : ℝ) (h₁ : c₁ + s₁ = 1) (h₂ : c₂ + s₂ = 1)
    (h₃ : c₃ + s₃ = 1) :
    c₁ * s₂ * s₃ + c₂ * s₁ * s₃ + c₃ * s₁ * s₂ + s₁ * c₂ * c₃ + s₂ * c₁ * c₃ + s₃ * c₁ * c₂
      + c₁ * c₂ * c₃ + s₁ * s₂ * s₃ = 1 := by
  have h : (c₁ + s₁) * (c₂ + s₂) * (c₃ + s₃) = 1 := by
    rw [h₁, h₂, h₃]
    ring
  nlinarith [h]

/-- The identity with `c_j = cos²α_j`, `s_j = sin²α_j`. -/
theorem threePartySinCosSquareIdentity (α₁ α₂ α₃ : ℝ) :
    (Real.cos α₁) ^ 2 * (Real.sin α₂) ^ 2 * (Real.sin α₃) ^ 2
      + (Real.cos α₂) ^ 2 * (Real.sin α₁) ^ 2 * (Real.sin α₃) ^ 2
      + (Real.cos α₃) ^ 2 * (Real.sin α₁) ^ 2 * (Real.sin α₂) ^ 2
      + (Real.sin α₁) ^ 2 * (Real.cos α₂) ^ 2 * (Real.cos α₃) ^ 2
      + (Real.sin α₂) ^ 2 * (Real.cos α₁) ^ 2 * (Real.cos α₃) ^ 2
      + (Real.sin α₃) ^ 2 * (Real.cos α₁) ^ 2 * (Real.cos α₂) ^ 2
      + (Real.cos α₁) ^ 2 * (Real.cos α₂) ^ 2 * (Real.cos α₃) ^ 2
      + (Real.sin α₁) ^ 2 * (Real.sin α₂) ^ 2 * (Real.sin α₃) ^ 2 = 1 := by
  have e1 := Real.sin_sq α₁
  have e2 := Real.sin_sq α₂
  have e3 := Real.sin_sq α₃
  exact threePartySquareIdentity _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)

/-- Half of the last line: the chain's upper value for `N ≥ 4`. -/
theorem one_half_mul_threePartySquareIdentity (c₁ c₂ c₃ s₁ s₂ s₃ : ℝ) (h₁ : c₁ + s₁ = 1)
    (h₂ : c₂ + s₂ = 1) (h₃ : c₃ + s₃ = 1) :
    (1 / 2) * (c₁ * s₂ * s₃ + c₂ * s₁ * s₃ + c₃ * s₁ * s₂ + s₁ * c₂ * c₃ + s₂ * c₁ * c₃
      + s₃ * c₁ * c₂ + c₁ * c₂ * c₃ + s₁ * s₂ * s₃) = 1 / 2 := by
  rw [threePartySquareIdentity c₁ c₂ c₃ s₁ s₂ s₃ h₁ h₂ h₃]
  ring

/-! ### Table 1: an explicit point of the SLOCC orbit of `ψ₆` -/

/-- `|ψ₇⟩ = |000⟩ + |011⟩ + |101⟩`, the unnormalised representative of Eq. (20). -/
def psi7 : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then 1
    else if a = 0 ∧ b = 1 ∧ c = 1 then 1
    else if a = 1 ∧ b = 0 ∧ c = 1 then 1 else 0

/-- SLOCC image `(A ⊗ I ⊗ I)(|000⟩ + |111⟩)` of `ψ₆ = |000⟩ + |111⟩` for
`A = [[1, 1], [ε, 0]]`: `(|0⟩ + ε|1⟩)|00⟩ + |0⟩|11⟩ = |000⟩ + ε|100⟩ + |011⟩`. -/
def psi6Orbit (ε : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a b c => (if a = 0 then 1 else (ε : ℂ)) * (if b = 0 then 1 else 0) * (if c = 0 then 1 else 0)
    + (if a = 0 then 1 else 0) * (if b = 1 then 1 else 0) * (if c = 1 then 1 else 0)

/-- `⟨f|g⟩` summed over the eight basis states. -/
noncomputable def inner3 (f g : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, star (f a b c) * g a b c

/-- Squared norm summed over the eight basis states. -/
noncomputable def normSq3 (f : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, Complex.normSq (f a b c)

theorem inner3_psi7_psi6Orbit (ε : ℝ) : inner3 psi7 (psi6Orbit ε) = 2 := by
  norm_num [inner3, psi7, psi6Orbit, Fin.sum_univ_two]

theorem normSq3_psi7 : normSq3 psi7 = 3 := by
  norm_num [normSq3, psi7, Fin.sum_univ_two]

theorem normSq3_psi6Orbit (ε : ℝ) : normSq3 (psi6Orbit ε) = 2 + ε ^ 2 := by
  simp [normSq3, psi6Orbit, Fin.sum_univ_two, Complex.normSq_apply, Complex.ofReal_re,
    Complex.ofReal_im]; ring

/-- Squared overlap of `ψ₇` with the orbit point `φ_ε`: `4 / (3(2 + ε²))`. -/
theorem psi6Orbit_psi7_squaredOverlap (ε : ℝ) :
    Complex.normSq (inner3 psi7 (psi6Orbit ε)) / (normSq3 psi7 * normSq3 (psi6Orbit ε))
      = 4 / (3 * (2 + ε ^ 2)) := by
  rw [inner3_psi7_psi6Orbit, normSq3_psi7, normSq3_psi6Orbit,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from (Complex.ofReal_ofNat 2).symm, Complex.normSq_ofReal]
  ring

/-- This family attains at most `2/3` (at `ε = 0`): a lower bound for the orbit supremum, which the
family itself never brings to `λ = 1`. -/
theorem psi6Orbit_psi7_squaredOverlap_le_two_thirds (ε : ℝ) :
    4 / (3 * (2 + ε ^ 2)) ≤ 2 / 3 := by
  have h : (0 : ℝ) < 3 * (2 + ε ^ 2) := by positivity
  rw [div_le_iff₀ h]
  nlinarith

theorem psi6Orbit_psi7_squaredOverlap_lt_one (ε : ℝ) : 4 / (3 * (2 + ε ^ 2)) < 1 := by
  have h : (0 : ℝ) < 3 * (2 + ε ^ 2) := by positivity
  rw [div_lt_iff₀ h]
  nlinarith

theorem psi6Orbit_psi7_squaredOverlap_tendsto :
    Filter.Tendsto (fun ε : ℝ => 4 / (3 * (2 + ε ^ 2))) (nhds 0) (nhds (2 / 3)) := by
  have h : (fun ε : ℝ => 4 / (3 * (2 + ε ^ 2))) = fun ε => 4 / (6 + 3 * ε ^ 2) := by
    funext ε
    ring
  rw [h]
  have hc : Continuous (fun ε : ℝ => 4 / (6 + 3 * ε ^ 2)) :=
    continuous_const.div (by continuity) (by
      intro ε
      positivity)
  have ht := hc.tendsto (0 : ℝ)
  norm_num at ht
  exact ht

/-- The family's best value `2/3` lies strictly below the stated supremum `λ = 1`, which is approached by
other points of the orbit (Table 1 and the text agree). -/
theorem familyBest_lt_statedSupremum : (2 / 3 : ℝ) < 1 := by norm_num

end QatlibQuantumEntanglement.Papers.HdimEmbed19
