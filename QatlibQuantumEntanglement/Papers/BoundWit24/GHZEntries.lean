module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

/-!
# Entries of a three-qubit GHZ-diagonal state

The projector mixture of Eq. (1) in [GulatiSinghDorai2024] is supported
on the diagonal and antidiagonal in the computational basis.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundWit24

open QatlibQuantumEntanglement.Concepts.Separability

/-- Bitwise complement on the last two qubits of a GHZ basis label. -/
def flipPair : (Bool × Bool) ≃ (Bool × Bool) where
  toFun p := (!p.1, !p.2)
  invFun p := (!p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The GHZ-projector mixture with weights indexed by bit pair and sign. -/
noncomputable def ghzMixture (w : (Bool × Bool) → Bool → ℝ) :
    Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ :=
  ComplementaryBasis.mixture flipPair w

/-- The mixture of Eq. (1) has no entry outside the diagonal and
antidiagonal, independently of its weight normalization. -/
theorem ghzMixture_apply_eq_zero (w : (Bool × Bool) → Bool → ℝ)
    (p q : Bool × (Bool × Bool)) (hdiag : p ≠ q)
    (hanti : q ≠ (!p.1, (!p.2.1, !p.2.2))) :
    ghzMixture w p q = 0 := by
  apply ComplementaryBasis.mixture_apply_eq_zero flipPair w p q hdiag
  rcases p with ⟨b, a⟩
  cases b <;> simpa [ComplementaryBasis.partner, flipPair] using hanti

end QatlibQuantumEntanglement.Papers.BoundWit24
