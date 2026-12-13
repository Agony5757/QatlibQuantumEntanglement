module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

/-!
# The finite steering coefficient Fourier diagonal

ArXiv:2110.15176v3, Eq. (7) and App. C, Eqs. (C9)–(C11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SteeringPure21

/-- The sum of Schmidt ratios contributing at a selected denominator. -/
noncomputable def ratios {d : ℕ} [NeZero d] (α : ZMod d → ℂ) (j : ZMod d) : ℂ :=
  ∑ i ∈ Finset.univ.erase j, α i / α j

/-- The Fourier steering coefficients, including the convenient zero
mode used in the expansion in Appendix C. -/
noncomputable def delta {d : ℕ} [NeZero d] (α : ZMod d → ℂ)
    (γ : ℂ) (k : ZMod d) : ℂ :=
  -(γ / (d : ℂ)) * ∑ j, ratios α j * ZMod.stdAddChar (-(k*j))

private theorem fourier_character_delta {d : ℕ} [NeZero d] (i j : ZMod d) :
    (∑ k, ZMod.stdAddChar (-(k*j)) * ZMod.stdAddChar (k*i)) =
      if i=j then (d : ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul, show ∀ k : ZMod d, -(k*j) + k*i = k*(i-j) from
    fun k => by ring]
  rw [AddChar.sum_mulShift (i-j) (ZMod.isPrimitive_stdAddChar d), ZMod.card]
  by_cases h : i = j
  · simp [h]
  · simp [h, sub_ne_zero.mpr h]

/-- All the Fourier modes together isolate the chosen denominator in
the Schmidt-ratio sum, exactly as in Eq. (C10). -/
theorem delta_fourier_diagonal {d : ℕ} [NeZero d] (α : ZMod d → ℂ)
    (γ : ℂ) (i : ZMod d) :
    (∑ k, delta α γ k * ZMod.stdAddChar (k*i)) = -γ * ratios α i := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  calc
    _ = -(γ / (d : ℂ)) * (∑ k : ZMod d, ∑ j, ratios α j *
          (ZMod.stdAddChar (-(k*j)) * ZMod.stdAddChar (k*i))) := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold delta
      rw [mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    _ = -(γ / (d : ℂ)) * (∑ j, ratios α j *
          ∑ k, ZMod.stdAddChar (-(k*j)) * ZMod.stdAddChar (k*i)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [fourier_character_delta, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
      calc
        _ = -(γ / (d : ℂ)) * (d : ℂ) * ratios α i := by ring
        _ = _ := by rw [neg_mul, div_mul_cancel₀ γ hd]

/-- With the prescribed zero mode, omitting that mode adds one to the
full Fourier diagonal expression. -/
theorem nonzero_delta_diagonal {d : ℕ} [NeZero d] (α : ZMod d → ℂ)
    (γ : ℂ) (hzero : delta α γ 0 = -1) (i : ZMod d) :
    (∑ k ∈ Finset.univ.erase 0, delta α γ k * ZMod.stdAddChar (k*i)) =
      1 - γ * ratios α i := by
  have h := Finset.sum_erase_add (f := fun k : ZMod d =>
    delta α γ k * ZMod.stdAddChar (k*i)) (Finset.univ : Finset (ZMod d))
    (Finset.mem_univ (0 : ZMod d))
  rw [delta_fourier_diagonal, zero_mul, AddChar.map_zero_eq_one, mul_one, hzero] at h
  calc
    _ = ((∑ k ∈ Finset.univ.erase 0, delta α γ k * ZMod.stdAddChar (k*i)) + -1) + 1 := by ring
    _ = _ := by rw [h]; ring

end QatlibQuantumEntanglement.Papers.SteeringPure21
