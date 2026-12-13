module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Pauli phases for parallel registers

McKague, arXiv:1609.09584v4, Eqs. (2)–(4), at the ideal reference state.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ParallelChsh16

/-- An n-qubit computational basis label. -/
abbrev Register (n : ℕ) := Fin n → ZMod 2

/-- The binary dot product determines the relative Pauli sign. -/
def dot {n : ℕ} (u v : Register n) : ZMod 2 := ∑ i, u i * v i

/-- The real sign associated with a binary phase. -/
noncomputable def phase (k : ZMod 2) : ℝ := if k = 0 then 1 else -1

private theorem phase_add (j k : ZMod 2) : phase (j + k) = phase j * phase k := by
  have hcases (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases j with rfl | rfl <;> rcases hcases k with rfl | rfl <;>
    simp [phase, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem phase_sq (j : ZMod 2) : phase j ^ 2 = 1 := by
  by_cases h : j = 0 <;> norm_num [phase, h]

/-- Computational-basis action of a parallel bit flip. -/
def flip {n : ℕ} (s : Register n) (ψ : Register n → ℝ) (u : Register n) : ℝ :=
  ψ (u + s)

/-- Computational-basis action of a parallel phase flip. -/
noncomputable def phaseFlip {n : ℕ} (t : Register n)
    (ψ : Register n → ℝ) (u : Register n) : ℝ :=
  phase (dot t u) * ψ u

/-- The reference Pauli families obey precisely the commutation signs of (3). -/
theorem parallel_phase_commute {n : ℕ} (s t : Register n)
    (ψ : Register n → ℝ) (u : Register n) :
    phaseFlip t (flip s ψ) u = phase (dot s t) * flip s (phaseFlip t ψ) u := by
  have hdot : dot t (u+s) = dot t u + dot s t := by
    simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_comm]
  simp only [phaseFlip, flip, hdot, phase_add]
  have h := phase_sq (dot s t)
  linear_combination -phase (dot t u) * ψ (u + s) * h

/-- The amplitude of the reference state on two n-bit registers. -/
noncomputable def target {n : ℕ} (u v : Register n) : ℝ :=
  phase (dot u v) / (2 : ℝ) ^ n

/-- The matched first-register bit and second-register phase relation is exact. -/
theorem target_flip {n : ℕ} (s u v : Register n) :
    target (u+s) v = phase (dot s v) * target u v := by
  have hdot : dot (u+s) v = dot u v + dot s v := by
    simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [target, target, hdot, phase_add, mul_comm (phase (dot u v)), mul_div_assoc]

/-- Every finite pair of registers gives a unit amplitude vector. -/
theorem target_normalized (n : ℕ) :
    (∑ u : Register n, ∑ v : Register n, target u v ^ 2) = 1 := by
  simp only [target, div_pow, phase_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rw [← mul_assoc, mul_comm, ← mul_assoc]
  field_simp

end QatlibQuantumEntanglement.Papers.ParallelChsh16
