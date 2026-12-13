module

public import QatlibQuantumEntanglement.Papers.AnyQubitSelf12.TiltedQubitTarget
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# The ideal parallel tilted-CHSH target

ArXiv:1609.03687v2, Eq. (84) and the ideal coordinate expansion in Appendix A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ParallelTilt16

open QatlibQuantumEntanglement.Papers.AnyQubitSelf12

/-- The parallel reference amplitude is the product of the individual
two-qubit Schmidt amplitudes, with unequal angles permitted. -/
noncomputable def amplitude {K : Type*} [Fintype K] (c s : K → ℝ)
    (u : K → Bool × Bool) : ℝ := ∏ i, target (c i) (s i) (u i)

/-- The total square norm of the product reference state is one whenever
each individual pair is normalized. -/
theorem amplitude_normalized {K : Type*} [Fintype K] [DecidableEq K] (c s : K → ℝ)
    (h : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    (∑ u : K → Bool × Bool, amplitude c s u ^ 2) = 1 := by
  simp_rw [amplitude, ← Finset.prod_pow]
  calc
    _ = ∏ i, ∑ b : Bool × Bool, target (c i) (s i) b ^ 2 :=
      (Fintype.prod_sum (fun i (b : Bool × Bool) => target (c i) (s i) b ^ 2)).symm
    _ = 1 := by simp [target_norm, h]

/-- Replacing one pair multiplies its new local amplitude by the unchanged
product over the other pairs. -/
theorem update_amplitude {K : Type*} [Fintype K] [DecidableEq K] (c s : K → ℝ)
    (u : K → Bool × Bool) (i : K) (b : Bool × Bool) :
    amplitude c s (Function.update u i b) =
      target (c i) (s i) b * ∏ j ∈ Finset.univ.erase i, target (c j) (s j) (u j) := by
  unfold amplitude
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- If any observed pair has mismatched bits, the parallel Schmidt
amplitude vanishes. -/
theorem mismatch_zero {K : Type*} [Fintype K] (c s : K → ℝ)
    (u : K → Bool × Bool) (i : K) (h : (u i).1 ≠ (u i).2) :
    amplitude c s u = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hb : u i with ⟨a,b⟩
  cases a <;> cases b <;> simp_all [target]

end QatlibQuantumEntanglement.Papers.ParallelTilt16
