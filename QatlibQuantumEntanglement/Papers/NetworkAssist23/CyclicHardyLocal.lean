module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The cyclic Hardy obstruction on finite local responses

ArXiv:2311.07266v2, §II Eq. (2), for any finite number of parties.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NetworkAssist23

/-- The local success probability is the product of all setting-U
positive-outcome probabilities. -/
noncomputable def success {I : Type*} [Fintype I] (u : I → ℝ) : ℝ := ∏ i, u i

/-- The comparison event is that all setting-D outcomes are negative. -/
noncomputable def comparison {I : Type*} [Fintype I] (d : I → ℝ) : ℝ := ∏ i, (1 - d i)

/-- For a single arbitrary local hidden label, vanishing forbidden
pair events imply the Hardy success is at most the comparison event. -/
theorem local_success_le {I : Type*} [Fintype I] (next : I → I) (u d : I → ℝ)
    (hu₀ : ∀ i, 0 ≤ u i) (hu₁ : ∀ i, u i ≤ 1) (hd₁ : ∀ i, d i ≤ 1)
    (hforbidden : ∀ i, d i * u (next i) = 0) :
    success u ≤ comparison d := by
  have hcomp : 0 ≤ comparison d :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hd₁ i)
  by_cases hpos : 0 < success u
  · have hU (i : I) : u i ≠ 0 := by
      intro h
      exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have hD (i : I) : d i = 0 := (mul_eq_zero.mp (hforbidden i)).resolve_right (hU (next i))
    unfold comparison
    simp only [hD, sub_zero, Finset.prod_const_one]
    exact Finset.prod_le_one₀ (fun i _ => hu₀ i) (fun i _ => hu₁ i)
  · exact (le_of_not_gt hpos).trans hcomp

/-- For a finite mixture of local responses, when all forbidden pair
marginals and the comparison event vanish, success also vanishes. -/
theorem mixture_success_zero {I L : Type*} [Fintype I] [Fintype L]
    (next : I → I) (w : L → ℝ) (u d : L → I → ℝ)
    (hw : ∀ l, 0 ≤ w l) (hu₀ : ∀ l i, 0 ≤ u l i) (hu₁ : ∀ l i, u l i ≤ 1)
    (hd₀ : ∀ l i, 0 ≤ d l i) (hd₁ : ∀ l i, d l i ≤ 1)
    (hforbidden : ∀ i, ∑ l, w l * (d l i * u l (next i)) = 0)
    (hcomp : ∑ l, w l * comparison (d l) = 0) :
    (∑ l, w l * success (u l)) = 0 := by
  apply le_antisymm _ (Finset.sum_nonneg fun l _ =>
    mul_nonneg (hw l) (Finset.prod_nonneg fun i _ => hu₀ l i))
  rw [← hcomp]
  apply Finset.sum_le_sum
  intro l _
  rcases (hw l).eq_or_lt with h | h
  · simp [← h]
  · apply mul_le_mul_of_nonneg_left _ h.le
    apply local_success_le next _ _ (hu₀ l) (hu₁ l) (hd₁ l)
    intro i
    have hnon (k : L) : 0 ≤ w k * (d k i * u k (next i)) :=
      mul_nonneg (hw k) (mul_nonneg (hd₀ k i) (hu₀ k (next i)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnon k)).mp
      (hforbidden i) l (Finset.mem_univ l)
    exact (mul_eq_zero.mp hz).resolve_left h.ne'

end QatlibQuantumEntanglement.Papers.NetworkAssist23
