module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depolarizing composition and constant-rate repeater accounting

ArXiv:2502.11174v2, Eqs. (1)–(7). Syndrome decoding and numerical HGP
thresholds remain separate from these exact scalar identities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MbDistill25

/-- f(p1,p2)=p1+p2−4p1p2/3 for independent depolarizing errors. -/
noncomputable def depCompose (p1 p2 : ℝ) : ℝ := p1 + p2 - 4 * p1 * p2 / 3

theorem depCompose_comm (p1 p2 : ℝ) : depCompose p1 p2 = depCompose p2 p1 := by
  unfold depCompose
  ring

theorem depCompose_zero_left (p : ℝ) : depCompose 0 p = p := by
  unfold depCompose
  ring

theorem depCompose_self (p : ℝ) : depCompose p p = 2 * p - 4 * p ^ 2 / 3 := by
  unfold depCompose
  ring

/-- Equivalent nonnegative sum for probabilities in [0,1]. -/
theorem depCompose_eq_nonneg_sum (p1 p2 : ℝ) :
    depCompose p1 p2 = p1 * (1 - p2) + p2 * (1 - p1) + 2 * p1 * p2 / 3 := by
  unfold depCompose
  ring

theorem depCompose_nonneg {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hq1 : p1 ≤ 1)
    (hp2 : 0 ≤ p2) (hq2 : p2 ≤ 1) : 0 ≤ depCompose p1 p2 := by
  rw [depCompose_eq_nonneg_sum]
  positivity

/-- The complement identity proves depCompose≤1 on probability inputs. -/
theorem depCompose_le_one {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hq1 : p1 ≤ 1)
    (hp2 : 0 ≤ p2) (hq2 : p2 ≤ 1) : depCompose p1 p2 ≤ 1 := by
  have h : 0 ≤ (1 - p1) * (1 - p2) + p1 * p2 / 3 := by positivity
  unfold depCompose
  nlinarith

/-- Input-Bell fidelity 1−f(p,p)=1−2p+4p²/3. -/
noncomputable def inputBellFidelity (p : ℝ) : ℝ := 1 - depCompose p p

theorem inputBellFidelity_eq (p : ℝ) :
    inputBellFidelity p = 1 - 2 * p + 4 * p ^ 2 / 3 := by
  unfold inputBellFidelity depCompose
  ring

/-- The fidelity quadratic has its exact square form and minimum 1/4. -/
theorem inputBellFidelity_square (p : ℝ) :
    inputBellFidelity p = 1 / 4 + 4 * (p - 3 / 4) ^ 2 / 3 := by
  rw [inputBellFidelity_eq]
  ring

theorem inputBellFidelity_lower {p : ℝ} : 1 / 4 ≤ inputBellFidelity p := by
  rw [inputBellFidelity_square]
  nlinarith [sq_nonneg (p - 3 / 4)]

theorem inputBellFidelity_vertex : inputBellFidelity (3 / 4) = 1 / 4 := by
  norm_num [inputBellFidelity_square]

/-- Accumulated first-order infidelity in the repeater model. -/
noncomputable def accumulatedInfidelity (N : ℕ) (pL pr : ℝ) : ℝ := N * pL + 2 * pr

theorem accumulatedInfidelity_nonneg {N : ℕ} {pL pr : ℝ}
    (hpL : 0 ≤ pL) (hpr : 0 ≤ pr) : 0 ≤ accumulatedInfidelity N pL pr := by
  unfold accumulatedInfidelity
  positivity

/-- The printed total-error threshold is 4.65%. -/
noncomputable def combinedErrorThreshold : ℝ := 0.0465

theorem combinedErrorThreshold_pos : 0 < combinedErrorThreshold := by
  norm_num [combinedErrorThreshold]

/-- Repeated Pauli-frame corrections cancel modulo two. -/
theorem pauli_frame_roundtrip (b r : Bool) : ((b.xor r).xor r) = b := by
  cases b <;> cases r <;> rfl

end QatlibQuantumEntanglement.Papers.MbDistill25
