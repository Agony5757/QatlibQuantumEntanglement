module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sequential star witness transfer factors

ArXiv:2206.03100v2, Eq. (11). Each branch uses the observer
gain followed by one transfer factor for each earlier observer.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeakStar22

/-- The product of earlier observers' transfer factors and the current gain. -/
noncomputable def branchFactor {M : Type*} [Fintype M] (quality : M → ℝ) (gain : ℝ) : ℝ :=
  gain * ∏ o, (1 + quality o) / 2

/-- The finite branch factor lies between zero and one at physical strengths. -/
theorem branchFactor_bounds {M : Type*} [Fintype M] (quality : M → ℝ) (gain : ℝ)
    (h₀ : ∀ o, 0 ≤ quality o) (h₁ : ∀ o, quality o ≤ 1)
    (hg₀ : 0 ≤ gain) (hg₁ : gain ≤ 1) :
    0 ≤ branchFactor quality gain ∧ branchFactor quality gain ≤ 1 := by
  have hnon : ∀ o, 0 ≤ (1 + quality o) / 2 := fun o => by linarith only [h₀ o]
  have hle : ∀ o, (1 + quality o) / 2 ≤ 1 := fun o => by linarith only [h₁ o]
  unfold branchFactor
  refine ⟨mul_nonneg hg₀ (Finset.prod_nonneg fun o _ => hnon o), ?_⟩
  simpa only [one_mul] using mul_le_mul hg₁
    (Finset.prod_le_one₀ (fun o _ => hnon o) (fun o _ => hle o))
    (Finset.prod_nonneg fun o _ => hnon o) zero_le_one

/-- The scalar star value is the baseline times the geometric aggregate
of the branch factors. -/
noncomputable def starValue {N : Type*} [Fintype N] (base : ℝ) (branch : N → ℝ) : ℝ :=
  base * (∏ i, branch i) ^ ((Fintype.card N : ℝ)⁻¹)

/-- The sequential observer factors can only reduce a nonnegative baseline. -/
theorem starValue_le_base {N : Type*} [Fintype N] (base : ℝ) (branch : N → ℝ)
    (hb : 0 ≤ base) (h₀ : ∀ i, 0 ≤ branch i) (h₁ : ∀ i, branch i ≤ 1) :
    starValue base branch ≤ base := by
  have hprod₀ := Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => h₀ i)
  have hprod₁ := Finset.prod_le_one₀ (fun i (_ : i ∈ Finset.univ) => h₀ i) (fun i _ => h₁ i)
  have hexp : 0 ≤ (Fintype.card N : ℝ)⁻¹ := by positivity
  unfold starValue
  simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hprod₀ hprod₁ hexp) hb

/-- Unit gains and unit transfer qualities recover the baseline exactly. -/
theorem starValue_unit {N : Type*} [Fintype N] {M : Type*} [Fintype M] (base : ℝ) :
    starValue base (fun _ : N => branchFactor (fun _ : M => 1) 1) = base := by
  norm_num [starValue, branchFactor]

end QatlibQuantumEntanglement.Papers.WeakStar22
