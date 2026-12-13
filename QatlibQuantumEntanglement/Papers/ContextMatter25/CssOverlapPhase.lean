module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# The exact Pauli phase of a CSS game query

ArXiv:2512.16886v1, §II, Eqs. (1)–(2) and Proposition 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ContextMatter25

/-- The number of sites with both X and Z selected. -/
def overlap {V : Type*} [Fintype V] (a b : V → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i && b i).card

/-- Each joint X and Z choice supplies the factor i in the local
Pauli observable convention of Eq. (2). -/
def tensorPhase {V : Type*} [Fintype V] (a b : V → Bool) : ℂ :=
  ∏ i, if a i && b i then Complex.I else 1

/-- The product of the local Pauli phases is the indicated power of i. -/
theorem tensor_phase_eq {V : Type*} [Fintype V] (a b : V → Bool) :
    tensorPhase a b = Complex.I ^ overlap a b := by
  simp [tensorPhase, overlap, ← Finset.prod_filter]

/-- On a CSS query with even overlap the phase is the real sign
of the half-overlap parity in the victory condition. -/
theorem even_phase_sign {V : Type*} [Fintype V] (a b : V → Bool)
    (h : ∃ k, overlap a b = 2*k) :
    tensorPhase a b = (-1 : ℂ) ^ (overlap a b / 2) := by
  obtain ⟨k, hk⟩ := h
  rw [tensor_phase_eq, hk, pow_mul, Complex.I_sq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Multiplying the stabilizer action by the Pauli phase gives precisely
the desired winning sign on any vector fixed by the code operator. -/
theorem winning_sign_action {V W : Type*} [Fintype V] (a b : V → Bool)
    (h : ∃ k, overlap a b = 2*k) (S : (W → ℂ) → W → ℂ) (v : W → ℂ)
    (hfix : S v = v) :
    tensorPhase a b • S v = ((-1 : ℂ) ^ (overlap a b / 2)) • v := by
  rw [hfix, even_phase_sign a b h]

end QatlibQuantumEntanglement.Papers.ContextMatter25
