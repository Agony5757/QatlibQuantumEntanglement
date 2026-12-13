module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite confidence hyperoctahedron certificates

The coordinate containment and vertex certification steps of arXiv:2305.03748v2,
§§III–IV and Appendix D.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FiniteBellAct23

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Positive or negative coordinate vector of the unit one-norm ball. -/
noncomputable def signedAxis (positive : Bool) (i : I) : I → ℝ :=
  Pi.single i (if positive then 1 else -1)

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    ∑ b, f b = f true + f false := by
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [hu]
  simp

private noncomputable def weight (x : I → ℝ) : Option (Bool × I) → ℝ
  | none => 1 - ∑ i, |x i|
  | some (true, i) => max (x i) 0
  | some (false, i) => max (-x i) 0

private noncomputable def point : Option (Bool × I) → (I → ℝ)
  | none => 0
  | some (s, i) => signedAxis s i

private theorem max_parts_add (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  by_cases h : 0 ≤ x
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · have hn := le_of_not_ge h
    simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), abs_of_nonpos hn]

omit [DecidableEq I] in
/-- The finite Euclidean unit ball lies in the one-norm ball scaled
by the square root of the number of tomographic coordinates. -/
theorem ellipsoid_in_scaled_oneBall (x : I → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) :
    (∑ i, |x i|) ≤ Real.sqrt (Fintype.card I : ℝ) := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |x i|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  exact hc.trans (by
    have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg (Fintype.card I : ℝ))
    simpa using h)

/-- Any convex confidence test containing all positive and negative
coordinate vertices contains the entire unit hyperoctahedron. -/
theorem oneBall_certified_by_vertices [Nonempty I] (S : Set (I → ℝ)) (hS : Convex ℝ S)
    (hv : ∀ s i, signedAxis s i ∈ S) (x : I → ℝ) (hx : ∑ i, |x i| ≤ 1) : x ∈ S := by
  let i₀ : I := Classical.choice ‹Nonempty I›
  have hzero : (0 : I → ℝ) ∈ S := by
    have hmid := hS (hv true i₀) (hv false i₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have he : (1 / 2 : ℝ) • signedAxis true i₀ + (1 / 2 : ℝ) • signedAxis false i₀ = 0 := by
      ext j
      by_cases hj : i₀ = j <;> simp [signedAxis, hj]
    exact he ▸ hmid
  have hn : ∀ i, 0 ≤ weight x i := by
    intro slot
    cases slot with
    | none => exact sub_nonneg.mpr hx
    | some slot =>
      obtain ⟨s, i⟩ := slot
      cases s <;> exact le_max_right _ _
  have ht : ∑ i, weight x i = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type, sum_bool]
    change 1 - (∑ i, |x i|) + ((∑ i, max (x i) 0) + ∑ i, max (-x i) 0) = 1
    rw [← Finset.sum_add_distrib]
    simp only [max_parts_add]
    linarith
  have hm : (∑ i, weight x i • point i) ∈ S := by
    apply hS.sum_mem (fun i _ => hn i) ht
    intro slot _
    cases slot with
    | none => exact hzero
    | some slot => exact hv slot.1 slot.2
  have he : (∑ i, weight x i • point i) = x := by
    rw [Fintype.sum_option, Fintype.sum_prod_type, sum_bool]
    funext j
    simp [point, weight, signedAxis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, eq_comm]
    simpa [sub_eq_add_neg] using (max_zero_sub_max_neg_zero_eq_self (x j)).symm
  exact he ▸ hm

end QatlibQuantumEntanglement.Papers.FiniteBellAct23
