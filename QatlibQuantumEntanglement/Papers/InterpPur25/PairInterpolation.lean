module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact two-protocol interpolation formulas

ArXiv:2511.09657v2, Eqs. (4)–(5), (11)–(18).
These are scalar conservation identities, separate from the asymptotic LOCC and finite-N optimality proofs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.InterpPur25

/-- Rate after weighting two protocols with unnormalised q weights. -/
noncomputable def interpolatedRate (qi Ri qj Rj : ℝ) : ℝ := (qi * Ri + qj * Rj) / (qi + qj)

/-- Fidelity with the same q weights. -/
noncomputable def interpolatedFidelity (qi Ri Fi qj Rj Fj : ℝ) : ℝ :=
  (qi * Ri * Fi + qj * Rj * Fj) / (qi * Ri + qj * Rj)

/-- Weights qk=pk Ik for the target rate between Rj and Ri. -/
noncomputable def leftWeight (Ri Rj target : ℝ) : ℝ := (target - Rj) / (Ri - Rj)

noncomputable def rightWeight (Ri Rj target : ℝ) : ℝ := (Ri - target) / (Ri - Rj)

/-- Eq. (16), fidelity at a fixed rate. -/
noncomputable def fidelityAtRate (Fi Ri Fj Rj target : ℝ) : ℝ :=
  (Fi * Ri * (target - Rj) + Fj * Rj * (Ri - target)) / (target * (Ri - Rj))

/-- Eq. (18), rate at a fixed target fidelity. -/
noncomputable def rateAtFidelity (Fi Ri Fj Rj target : ℝ) : ℝ :=
  (Fj - Fi) * Ri * Rj / (Ri * (target - Fi) + Rj * (Fj - target))

theorem interpolatedRate_left {Ri qj Rj : ℝ} (h : qj + qj ≠ 0) :
    interpolatedRate 0 Ri qj Rj = Rj := by
  have hj : qj ≠ 0 := by
    intro hj
    apply h
    rw [hj]
    ring
  unfold interpolatedRate
  field_simp [hj]
  ring

theorem interpolatedRate_right {qi Ri Rj : ℝ} (h : qi + qi ≠ 0) :
    interpolatedRate qi Ri 0 Rj = Ri := by
  have hi : qi ≠ 0 := by
    intro hi
    apply h
    rw [hi]
    ring
  unfold interpolatedRate
  field_simp [hi]
  ring

/-- Common positive scaling of q weights leaves the rate unchanged. -/
theorem interpolatedRate_scale {qi Ri qj Rj c : ℝ}
    (h : qi + qj ≠ 0) (hc : c ≠ 0) :
    interpolatedRate (c * qi) Ri (c * qj) Rj = interpolatedRate qi Ri qj Rj := by
  unfold interpolatedRate
  field_simp [h, hc]

/-- The q weights reproduce the intended target rate exactly. -/
theorem target_weights_rate {Ri Rj target : ℝ}
    (hij : Ri ≠ Rj) :
    interpolatedRate (leftWeight Ri Rj target) Ri (rightWeight Ri Rj target) Rj = target := by
  unfold interpolatedRate leftWeight rightWeight
  field_simp [sub_ne_zero.mpr hij]
  ring

/-- The same weights give the displayed fixed-rate fidelity. -/
theorem target_weights_fidelity {Fi Ri Fj Rj target : ℝ}
    (hij : Ri ≠ Rj) :
    interpolatedFidelity (leftWeight Ri Rj target) Ri Fi
      (rightWeight Ri Rj target) Rj Fj = fidelityAtRate Fi Ri Fj Rj target := by
  have hden : leftWeight Ri Rj target * Ri + rightWeight Ri Rj target * Rj = target := by
    unfold leftWeight rightWeight
    field_simp [sub_ne_zero.mpr hij]
    ring
  rw [interpolatedFidelity, hden]
  have hnum : (leftWeight Ri Rj target * Ri * Fi + rightWeight Ri Rj target * Rj * Fj) =
      (Fi * Ri * (target - Rj) + Fj * Rj * (Ri - target)) / (Ri - Rj) := by
    unfold leftWeight rightWeight
    field_simp [sub_ne_zero.mpr hij]
  rw [hnum, div_div]
  unfold fidelityAtRate
  ring

/-- Fidelity endpoints agree with their constituent protocols. -/
theorem fidelityAtRate_left {Fi Ri Fj Rj target : ℝ} (hij : Ri ≠ Rj) (ht : target ≠ 0) :
    fidelityAtRate Fi Ri Fj Rj target = fidelityAtRate Fj Rj Fi Ri target := by
  unfold fidelityAtRate
  field_simp [sub_ne_zero.mpr hij, ht]
  ring_nf

/-- The reciprocal-cost form is algebraically equivalent to the rate mixture. -/
theorem rateAtFidelity_eq_one_div {Fi Ri Fj Rj target : ℝ}
    (hRi : Ri ≠ 0) (hRj : Rj ≠ 0) (hF : Fj - Fi ≠ 0)
    (hden : Ri * (target - Fi) + Rj * (Fj - target) ≠ 0) :
    rateAtFidelity Fi Ri Fj Rj target =
      1 / ((target - Fi) / (Fj - Fi) / Rj + (Fj - target) / (Fj - Fi) / Ri) := by
  unfold rateAtFidelity
  field_simp [hRi, hRj, hden, hF]

end QatlibQuantumEntanglement.Papers.InterpPur25
