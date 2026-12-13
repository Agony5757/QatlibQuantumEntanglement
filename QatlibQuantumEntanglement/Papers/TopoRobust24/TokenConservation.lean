module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite token conservation and the two triangle orientations

ArXiv:2406.09510v1, App. B, the token-counting strategy and triangle
refinement preceding Eq. (B5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TopoRobust24

/-- Each party's output is the total number of delivered tokens. -/
def received {S A : Type*} [Fintype S] (tokens : S → A → ℕ) (a : A) : ℕ :=
  ∑ s, tokens s a

/-- For any finite topology, a fixed number of tokens emitted by
each source gives a fixed global sum of party outputs. -/
theorem total_tokens {S A : Type*} [Fintype S] [Fintype A]
    (tokens : S → A → ℕ) (n : S → ℕ) (h : ∀ s, (∑ a, tokens s a) = n s) :
    (∑ a, received tokens a) = ∑ s, n s := by
  simp only [received]
  rw [Finset.sum_comm]
  simp only [h]

/-- On a triangle with one token on every edge, a true edge bit sends
its token forward and a false bit sends it backward. -/
def triangleCount (t : Fin 3 → Bool) (i : Fin 3) : ℕ :=
  (if t (i+2) then 1 else 0) + if t i then 0 else 1

/-- The all-one coarse outcome occurs exactly for the two consistent
cyclic orientations, which are the two branches in the triangle analysis. -/
theorem triangle_all_one_iff (t : Fin 3 → Bool) :
    (∀ i, triangleCount t i = 1) ↔ (∀ i, t i = t 0) := by
  have quantify (p : Fin 3 → Prop) :
      (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  simp only [quantify]
  cases h₀ : t 0 <;> cases h₁ : t 1 <;> cases h₂ : t 2 <;>
    norm_num [triangleCount, h₀, h₁, h₂]

end QatlibQuantumEntanglement.Papers.TopoRobust24
