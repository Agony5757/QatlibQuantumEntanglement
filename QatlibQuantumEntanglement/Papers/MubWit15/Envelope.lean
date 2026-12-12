module

public import QatlibQuantumEntanglement.Papers.MubWit15.FourQubitPpt

/-!
# Nonlinear value for the four-qubit example

The example of Eq. (44) gives the value in Eq. (46) when inserted in the
one-angle specialization of the envelope of Eq. (40).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubWit15

/-- The real-valued envelope in Eq. (40) at mixing parameter one.
The second angular term has zero weight. -/
noncomputable def envelopeAtOne (w : (Bool × Bool × Bool) → Bool → ℝ) (a₀ a₁ : ℝ) : ℝ :=
  let mass := ∑ p : Bool × Bool, (w (true, p) false + w (true, p) true)
  let diff (p : Bool × Bool × Bool) := w p false - w p true
  let x := diff (true, false, true) + diff (true, true, false)
  let y := diff (true, false, false) - diff (true, true, true)
  let sign := if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0
  1 + a₀ * (1 - 2 * mass) + 4 * a₁ * Real.sqrt (x ^ 2 + y ^ 2) * sign

/-- Eq. (46) for the weights in Eq. (44) and mixing parameter one. -/
theorem eq44_envelope_value (a₀ a₁ : ℝ) :
    envelopeAtOne exampleWeights a₀ a₁ = 1 + Real.sqrt 2 * a₁ := by
  have hmass : (∑ p : Bool × Bool, (exampleWeights (true, p) false +
      exampleWeights (true, p) true)) = 1 / 2 := by
    simp only [exampleWeights_pairSum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool]
    norm_num
  have hsqrt : Real.sqrt (1 / 8) = Real.sqrt 2 / 4 := by
    rw [show (1 / 8 : ℝ) = 2 / 16 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  unfold envelopeAtOne
  dsimp only
  rw [hmass]
  norm_num [exampleWeights, hsqrt]
  ring

/-- The branch a₁ = −1 of Eq. (46) has strict negative value. -/
theorem eq44_envelope_negative (a₀ : ℝ) : envelopeAtOne exampleWeights a₀ (-1) < 0 := by
  rw [eq44_envelope_value]
  have hs : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  linarith

end QatlibQuantumEntanglement.Papers.MubWit15
