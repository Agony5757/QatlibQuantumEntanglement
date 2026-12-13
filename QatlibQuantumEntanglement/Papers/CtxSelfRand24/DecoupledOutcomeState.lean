module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# The ideal product classical–quantum outcome state

ArXiv:2409.20082v1, Eqs. (2)–(4). This file treats the fixed quantum
environment in the ideal rank-one experiment and finite outcomes.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CtxSelfRand24

open Matrix
open scoped Kronecker ComplexOrder

variable {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]

/-- A classical probability distribution tensored with the single
environment state shared by all outcome blocks. -/
noncomputable def cqState (p : A → ℝ) (ρ : Matrix E E ℂ) : Matrix (A × E) (A × E) ℂ :=
  Matrix.diagonal (fun a => (p a : ℂ)) ⊗ₖ ρ

omit [Fintype A] [Fintype E] in
/-- The classical outcome blocks are precisely the reported weights times
the same environment operator. -/
theorem cqState_apply (p : A → ℝ) (ρ : Matrix E E ℂ) (a b : A) (i j : E) :
    cqState p ρ (a,i) (b,j) = if a = b then (p a : ℂ) * ρ i j else 0 := by
  by_cases h : a = b <;> simp [cqState, h]

/-- Nonnegative weights and a positive environment give a positive cq state. -/
theorem cqState_pos (p : A → ℝ) (ρ : Matrix E E ℂ) (hp : ∀ a, 0 ≤ p a)
    (hρ : ρ.PosSemidef) : (cqState p ρ).PosSemidef := by
  apply Matrix.PosSemidef.kronecker _ hρ
  exact Matrix.PosSemidef.diagonal fun a => Complex.zero_le_real.mpr (hp a)

omit [Fintype E] in
/-- Forgetting the classical outcome recovers exactly the same environment
state when the classical weights sum to one. -/
theorem environment_marginal (p : A → ℝ) (ρ : Matrix E E ℂ)
    (h : ∑ a, p a = 1) (i j : E) :
    (∑ a, cqState p ρ (a,i) (a,j)) = ρ i j := by
  have hc : (∑ a, (p a : ℂ)) = 1 := by exact_mod_cast h
  simp only [cqState_apply, ite_true]
  rw [← Finset.sum_mul, hc, one_mul]

/-- With normalized classical weights, the cq state has the environment's trace. -/
theorem cqState_trace (p : A → ℝ) (ρ : Matrix E E ℂ) (hp : ∑ a, p a = 1) :
    (cqState p ρ).trace = ρ.trace := by
  have hc : (∑ a, (p a : ℂ)) = 1 := by exact_mod_cast hp
  rw [cqState, Matrix.trace_kronecker, Matrix.trace_diagonal, hc, one_mul]

end QatlibQuantumEntanglement.Papers.CtxSelfRand24
