module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine parity-oblivious response tables

ArXiv:2505.19581v1, Eqs. (2)–(4), in the finite uniformly sampled
bit-string model.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConstrainedPM25

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The real sign of one bit. -/
def sign (x : Bool) : ℝ := if x then -1 else 1

/-- The sign distinguishing the two parity classes of a given mask. -/
noncomputable def parity (mask : Finset K) (x : K → Bool) : ℝ :=
  ∏ i ∈ mask, sign (x i)

private def toggle (j : K) (x : K → Bool) : K → Bool :=
  Function.update x j (!x j)

omit [Fintype K] in
private theorem toggle_twice (j : K) (x : K → Bool) : toggle j (toggle j x) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp [toggle]
  · simp [toggle, Function.update_of_ne h]

private def toggleEquiv (j : K) : (K → Bool) ≃ (K → Bool) where
  toFun := toggle j
  invFun := toggle j
  left_inv := toggle_twice j
  right_inv := toggle_twice j

omit [Fintype K] in
private theorem parity_toggle (mask : Finset K) (j : K) (hm : j ∈ mask) (x : K → Bool) :
    parity mask (toggle j x) = -parity mask x := by
  have he : (∏ i ∈ mask.erase j, sign (toggle j x i)) =
      ∏ i ∈ mask.erase j, sign (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [toggle, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  unfold parity
  rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm, he]
  change sign ((toggle j x) j) * _ = _
  rw [toggle, Function.update_self]
  cases x j <;> simp [sign]

private theorem parity_sum_zero (mask : Finset K) (j : K) (hm : j ∈ mask)
    (f : (K → Bool) → ℝ) (hf : ∀ x, f (toggle j x) = f x) :
    (∑ x, parity mask x * f x) = 0 := by
  let term (x : K → Bool) := parity mask x * f x
  have hre := Fintype.sum_equiv (toggleEquiv j) (fun x => term (toggle j x)) term (fun _ => rfl)
  have hc : (∑ x, term (toggle j x)) = -(∑ x, term x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp [term, parity_toggle mask j hm, hf]
  change (∑ x, term x) = 0
  linarith only [hre, hc]

/-- An affine response uses a constant term and one response term per input bit. -/
noncomputable def affine (c : ℝ) (w : K → ℝ) (x : K → Bool) : ℝ :=
  c + ∑ i, w i * sign (x i)

/-- An affine response has zero signed parity sum for every mask containing
two distinct indices, which is equality of its two parity-class totals. -/
theorem affine_parity_oblivious (mask : Finset K) (i j : K)
    (hi : i ∈ mask) (hj : j ∈ mask) (hij : i ≠ j)
    (c : ℝ) (w : K → ℝ) :
    (∑ x, parity mask x * affine c w x) = 0 := by
  have hc := parity_sum_zero mask i hi (fun _ => c) (fun _ => rfl)
  have hw (k : K) : (∑ x, parity mask x * (w k * sign (x k))) = 0 := by
    have hex : ∃ l ∈ mask, k ≠ l := by
      by_cases h : k = i
      · exact ⟨j,hj,h.trans_ne hij⟩
      · exact ⟨i,hi,h⟩
    obtain ⟨l,hl,hn⟩ := hex
    apply parity_sum_zero mask l hl
    intro x
    rw [toggle, Function.update_of_ne hn]
  simp only [affine, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (K → Bool)))]
  simp [hc, hw]

end QatlibQuantumEntanglement.Papers.ConstrainedPM25
