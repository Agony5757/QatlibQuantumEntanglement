module

public import QatlibQuantumEntanglement.Papers.NessBell20.XStateChshParameters
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pure Schmidt case of the concurrence–Bell relation

ArXiv:1909.00346v1, Eqs. (8), (9), and (12).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConcurBell19

/-- The concurrence of the real, nonnegative Schmidt amplitudes. -/
def concurrence (a b : ℝ) : ℝ := 2*a*b

/-- The source's normalized Bell-nonlocality function of the
two-largest-correlation energy. -/
noncomputable def nonlocality (M : ℝ) : ℝ := Real.sqrt (max 0 (M-1))

/-- The two largest pair squares for the normalized pure Schmidt
state give energy one plus concurrence squared. -/
theorem schmidt_energy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a^2+b^2=1) :
    NessBell20.energy (a^2) 0 0 (b^2) (a*b) 0 = 1 + concurrence a b ^ 2 := by
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hprod : 2*a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  have hs : (2*a*b)^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1)).2 hprod
  unfold NessBell20.energy concurrence
  rw [show a^2+b^2-0-0 = 1 by linarith]
  have h₁ : 8*((a*b)^2+(0:ℝ)^2) = 2*(2*a*b)^2 := by ring
  have h₂ : (1:ℝ)^2+4*(a*b+0)^2 = 1+(2*a*b)^2 := by ring
  rw [h₁,h₂,max_eq_right (by linarith)]

/-- The pure Schmidt state saturates the upper envelope N=C in Eq. (12). -/
theorem schmidt_nonlocality (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a^2+b^2=1) :
    nonlocality (NessBell20.energy (a^2) 0 0 (b^2) (a*b) 0) = concurrence a b := by
  rw [schmidt_energy a b ha hb hn]
  unfold nonlocality
  rw [show 1+concurrence a b ^ 2-1 = concurrence a b ^ 2 by ring,
    max_eq_right (sq_nonneg _), Real.sqrt_sq]
  unfold concurrence
  positivity

/-- The pure-state CHSH diagnostic exceeds two exactly for positive
concurrence. -/
theorem schmidt_violation (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a^2+b^2=1) :
    2 < 2 * Real.sqrt (NessBell20.energy (a^2) 0 0 (b^2) (a*b) 0) ↔ 0 < concurrence a b := by
  rw [NessBell20.visibility_iff, schmidt_energy a b ha hb hn]
  have hc : 0 ≤ concurrence a b := by unfold concurrence; positivity
  constructor
  · intro h
    by_contra! hc'
    have hz := le_antisymm hc' hc
    rw [hz] at h
    norm_num at h
  · intro h
    have hsq := sq_pos_of_pos h
    linarith

end QatlibQuantumEntanglement.Papers.ConcurBell19
