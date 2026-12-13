module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Finite shifts and phase observables for the qudit graph construction

ArXiv:2212.07133v1, Eq. (15), with a multiplicative phase on the
finite additive basis labels.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuditGraph22

variable {G : Type*} [AddCommGroup G]

/-- The positive basis-label shift acts on coordinates by the inverse shift. -/
def shift (t : G) (v : G → ℂ) (i : G) : ℂ := v (i - t)

/-- The diagonal phase observable on the chosen finite basis. -/
def phaseOp (χ : G → ℂ) (v : G → ℂ) (i : G) : ℂ := χ i * v i

/-- The forward shift and a diagonal character obey the exact Weyl relation. -/
theorem phase_shift (χ : G → ℂ)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (t : G) (v : G → ℂ) (i : G) :
    phaseOp χ (shift t v) i = χ t * shift t (phaseOp χ v) i := by
  have h : χ i = χ t * χ (i-t) := by rw [← hχ, add_sub_cancel]
  simp only [phaseOp, shift, ← mul_assoc, ← h]

/-- The conventional qudit relation has the inverse phase on the
right-hand expression for XZ. -/
theorem inverse_phase_shift {d : ℕ} (χ : ZMod d → ℂ)
    (hχ : ∀ a b, χ (a+b) = χ a * χ b) (h : χ 1 ≠ 0)
    (v : ZMod d → ℂ) (i : ZMod d) :
    shift 1 (phaseOp χ v) i = (χ 1)⁻¹ * phaseOp χ (shift 1 v) i := by
  rw [phase_shift χ hχ, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The finite shift preserves the squared norm of each vector. -/
theorem shift_norm [Fintype G] (t : G) (v : G → ℂ) :
    (∑ i, Complex.normSq (shift t v i)) = ∑ i, Complex.normSq (v i) := by
  let e : G ≃ G := Equiv.addRight (-t)
  exact Fintype.sum_equiv e _ _ (fun i => by simp [e, shift, sub_eq_add_neg])

end QatlibQuantumEntanglement.Papers.QuditGraph22
