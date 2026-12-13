module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Product postselection on independent finite sources

ArXiv:2501.14027v1, Propositions 1–2 and Eqs. (2)–(3),
for a diagonal finite model of source effects.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.UnreliableNet25

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : I → Type*} [∀ i, Fintype (Ω i)]

/-- The unnormalized independent-source accepted mass. -/
noncomputable def accepted (p accept : ∀ i, Ω i → ℝ) (hidden : ∀ i, Ω i) : ℝ :=
  ∏ i, p i (hidden i) * accept i (hidden i)

/-- The success probability is the product of the separately accepted
weights of all sources. -/
theorem acceptance_factorizes (p accept : ∀ i, Ω i → ℝ) :
    (∑ hidden, accepted p accept hidden) = ∏ i, ∑ h, p i h * accept i h := by
  exact (Fintype.prod_sum (fun i h => p i h * accept i h)).symm

/-- After successful product filtering the finite source posterior remains
independent, with each source normalized by its own accepted weight. -/
theorem posterior_factorizes (p accept : ∀ i, Ω i → ℝ) (hidden : ∀ i, Ω i) :
    accepted p accept hidden / (∑ y, accepted p accept y) =
      ∏ i, (p i (hidden i) * accept i (hidden i)) / (∑ h, p i h * accept i h) := by
  rw [acceptance_factorizes, accepted, Finset.prod_div_distrib]

/-- Positive local accepted weights make the conditioned distribution
normalized on its whole finite source space. -/
theorem posterior_normalized (p accept : ∀ i, Ω i → ℝ)
    (hp : ∀ i, 0 < ∑ h, p i h * accept i h) :
    (∑ hidden, accepted p accept hidden / (∑ y, accepted p accept y)) = 1 := by
  rw [← Finset.sum_div, acceptance_factorizes, div_self (Finset.prod_pos (fun i _ => hp i)).ne']

end QatlibQuantumEntanglement.Papers.UnreliableNet25
