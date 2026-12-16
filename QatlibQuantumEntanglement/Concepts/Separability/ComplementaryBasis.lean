module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

/-!
# Complementary pairs in a product basis

Three- and four-qubit GHZ-diagonal models both use projectors onto the
symmetric and antisymmetric vectors of disjoint computational-basis pairs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

variable {ι : Type*} [DecidableEq ι]

/-- Exchange the two members of each computational-basis pair. -/
def partner (e : ι ≃ ι) (p : Bool × ι) : Bool × ι :=
  if p.1 then (false, e.symm p.2) else (true, e p.2)

/-- The two supported amplitudes have magnitude `1 / √2`, with relative sign `(-1)^s`. -/
noncomputable def vector (e : ι ≃ ι) (a : ι) (s : Bool) : QState (Bool × ι) :=
  fun p => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    (if p = (false, a) then 1 else if p = (true, e a) then (if s then -1 else 1) else 0)

/-- A diagonal mixture of the complementary-pair projectors. -/
noncomputable def mixture [Fintype ι] (e : ι ≃ ι) (w : ι → Bool → ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  ∑ a, ∑ s, (w a s : ℂ) • outerProduct (vector e a s)

/-- Entries outside the diagonal and the complementary pairs vanish. -/
theorem mixture_apply_eq_zero [Fintype ι] (e : ι ≃ ι) (w : ι → Bool → ℝ)
    (p q : Bool × ι) (hdiag : p ≠ q) (hpair : q ≠ partner e p) :
    mixture e w p q = 0 := by
  simp only [mixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProduct_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
  by_cases h₁ : p = (false, a)
  · have h₂ : q ≠ (false, a) := fun h => hdiag (h₁.trans h.symm)
    have h₃ : q ≠ (true, e a) := by simpa [h₁, partner] using hpair
    simp [vector, h₂, h₃]
  by_cases h₂ : p = (true, e a)
  · have h₃ : q ≠ (false, a) := by simpa [h₂, partner] using hpair
    have h₄ : q ≠ (true, e a) := fun h => hdiag (h₂.trans h.symm)
    simp [vector, h₃, h₄]
  · simp [vector, h₁, h₂]

end QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis
