module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite modular Fourier tests for GHZ correlators

Augusiak et al., arXiv:1907.10116v1, Eqs. (20)–(22), (29), and (33).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GhzTailor19

/-- A deterministic product of local outcome phases gives the root
raised to the summed weighted outputs. -/
theorem deterministic_product {I : Type*} [Fintype I] (omega : ℂ) (a k : I → ℕ) :
    (∏ i, omega ^ (a i * k i)) = omega ^ (∑ i, a i * k i) := by
  rw [Finset.prod_pow_eq_pow_sum]

/-- The geometric Fourier sum vanishes unless the weighted modular
constraint holds, when it is the dimension itself. -/
theorem modular_sum {d : ℕ} {omega : ℂ} (h : IsPrimitiveRoot omega d) (k : ℕ) :
    (∑ j ∈ Finset.range d, (omega ^ k) ^ j) = if d ∣ k then (d : ℂ) else 0 := by
  classical
  by_cases hdiv : d ∣ k
  · simp [hdiv, (h.pow_eq_one_iff_dvd k).2 hdiv]
  · have hne : omega ^ k ≠ 1 := fun he => hdiv ((h.pow_eq_one_iff_dvd k).1 he)
    have hp : (omega ^ k) ^ d = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
    have hz := geom_sum_mul (omega ^ k) d
    rw [hp, sub_self] at hz
    simp only [ite_eq_right hdiv]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)

/-- With positive outcome dimension the normalized Fourier sum recovers
the indicator of a deterministic modular event. -/
theorem modular_indicator {d : ℕ} {omega : ℂ} (hd : 0 < d) (h : IsPrimitiveRoot omega d) (k : ℕ) :
    (∑ j ∈ Finset.range d, (omega ^ k) ^ j) / (d : ℂ) = if d ∣ k then 1 else 0 := by
  rw [modular_sum h]
  by_cases hdiv : d ∣ k
  · simp [hdiv, Nat.ne_of_gt hd]
  · simp [hdiv]

/-- A finite convex mixture of unit outcome phases has modulus at most one. -/
theorem correlation_norm_le {H : Type*} [Fintype H] (w : H → ℝ) (k : H → ℕ)
    (omega : ℂ) (hw : ∀ h, 0 ≤ w h) (hn : ∑ h, w h = 1) (homega : ‖omega‖ = 1) :
    ‖∑ h, (w h : ℂ) * omega ^ k h‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have h (t : H) : ‖(w t : ℂ) * omega ^ k t‖ = w t := by
    simp [norm_pow, homega, abs_of_nonneg (hw t)]
  simp only [h, hn, le_refl]

end QatlibQuantumEntanglement.Papers.GhzTailor19
