module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Eight CHSH variants under local output relabeling

ArXiv:2511.02914v1, §II A, the eight binary CHSH game variants
`a ⊕ b = x y ⊕ γ₁ x ⊕ γ₂ y ⊕ γ₀`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GptRelabel25

/-- Winning predicate of the CHSH variant indexed by `(γ₀, γ₁, γ₂)`. -/
def chshWin (γ₀ γ₁ γ₂ x y a b : Bool) : Bool :=
  (xor a b) == xor (xor (xor (x && y) (γ₁ && x)) (γ₂ && y)) γ₀

/-- Local output relabeling on Alice's answer `a ↦ a ⊕ (γ₁ x) ⊕ γ₀`. -/
def relabelA (γ₀ γ₁ x a : Bool) : Bool :=
  xor a (xor (γ₁ && x) γ₀)

/-- Local output relabeling on Bob's answer `b ↦ b ⊕ (γ₂ y)`. -/
def relabelB (γ₂ y b : Bool) : Bool :=
  xor b (γ₂ && y)

/-- Every one of the eight CHSH variants coincides with the standard CHSH
predicate composed with the corresponding local output relabeling. -/
theorem chshWin_eq_standard_relabeled (γ₀ γ₁ γ₂ x y a b : Bool) :
    chshWin γ₀ γ₁ γ₂ x y a b =
      chshWin false false false x y (relabelA γ₀ γ₁ x a) (relabelB γ₂ y b) := by
  cases γ₀ <;> cases γ₁ <;> cases γ₂ <;> cases x <;> cases y <;> cases a <;> cases b <;> rfl

/-- Uniform-input winning probability of the `(γ₀, γ₁, γ₂)` CHSH variant. -/
noncomputable def chshScore (γ₀ γ₁ γ₂ : Bool)
    (p : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  (∑ x : Bool, ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
    if chshWin γ₀ γ₁ γ₂ x y a b then p x y a b else 0) / 4

/-- Locally output-relabeled correlation `p'(x, y, a, b) = p(x, y, a ⊕ γ₁ x ⊕ γ₀, b ⊕ γ₂ y)`. -/
def relabelCorr (γ₀ γ₁ γ₂ : Bool)
    (p : Bool → Bool → Bool → Bool → ℝ) (x y a b : Bool) : ℝ :=
  p x y (relabelA γ₀ γ₁ x a) (relabelB γ₂ y b)

/-- The winning probability of any of the eight CHSH variants on `p` equals the
standard CHSH winning probability of the locally output-relabeled correlation. -/
theorem chshScore_eq_standard_relabeled (γ₀ γ₁ γ₂ : Bool)
    (p : Bool → Bool → Bool → Bool → ℝ) :
    chshScore γ₀ γ₁ γ₂ p = chshScore false false false (relabelCorr γ₀ γ₁ γ₂ p) := by
  cases γ₀ <;> cases γ₁ <;> cases γ₂ <;>
    simp [chshScore, relabelCorr, chshWin, relabelA, relabelB] <;> ring

end QatlibQuantumEntanglement.Papers.GptRelabel25
