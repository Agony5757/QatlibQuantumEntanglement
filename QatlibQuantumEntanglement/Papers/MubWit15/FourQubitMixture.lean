module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

/-!
# Four-qubit complementary-pair mixture

The sixteen basis vectors in §2 of [AghayarEtAl2015] pair `|0abc⟩` with
its bitwise complement. Equation (5) mixes their projectors.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubWit15

open QatlibQuantumEntanglement.Concepts.Separability

/-- Bitwise complement on the last three qubits of a four-qubit basis label. -/
def flipTriple : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun p := (!p.1, !p.2.1, !p.2.2)
  invFun p := (!p.1, !p.2.1, !p.2.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The weight of each complementary-pair projector is indexed by the
three low bits of its first basis label and by its relative sign. -/
noncomputable def fourQubitMixture (w : (Bool × Bool × Bool) → Bool → ℝ) :
    Matrix (Bool × (Bool × Bool × Bool)) (Bool × (Bool × Bool × Bool)) ℂ :=
  ComplementaryBasis.mixture flipTriple w

/-- The matrix of Eq. (5) in the computational basis has only diagonal and
antidiagonal entries. -/
theorem fourQubitMixture_apply_eq_zero (w : (Bool × Bool × Bool) → Bool → ℝ)
    (p q : Bool × (Bool × Bool × Bool)) (hdiag : p ≠ q)
    (hanti : q ≠ (!p.1, (!p.2.1, !p.2.2.1, !p.2.2.2))) :
    fourQubitMixture w p q = 0 := by
  apply ComplementaryBasis.mixture_apply_eq_zero flipTriple w p q hdiag
  rcases p with ⟨b, a⟩
  cases b <;> simpa [ComplementaryBasis.partner, flipTriple] using hanti

end QatlibQuantumEntanglement.Papers.MubWit15
