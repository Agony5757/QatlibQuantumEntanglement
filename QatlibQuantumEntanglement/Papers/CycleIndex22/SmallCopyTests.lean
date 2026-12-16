module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
import Mathlib.Tactic.Ring

/-!
# Two- and three-copy cycle-index acceptance formulas

arXiv:2208.14596v3, Theorem 2.2. For two and three copies the permutation
average is evaluated directly in terms of traces of powers.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CycleIndex22

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two-copy average over the identity and transposition. -/
noncomputable def twoCopyAcceptance (ρ : Matrix I I ℂ) : ℂ :=
  ((ρ ⊗ₖ ρ).trace + ((ρ ⊗ₖ ρ) * permMatrix Prod.swap).trace) / 2

/-- Theorem 2.2 at two copies. -/
theorem twoCopyAcceptance_eq_trace_powers (ρ : Matrix I I ℂ) :
    twoCopyAcceptance ρ = (ρ.trace ^ 2 + (ρ ^ 2).trace) / 2 := by
  rw [twoCopyAcceptance, Matrix.trace_kronecker,
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.trace_kron_swap, pow_two, pow_two]

/-- In particular the two-copy acceptance depends on the purity of a
trace-one reduced state. -/
theorem twoCopyAcceptance_of_trace_one (ρ : Matrix I I ℂ) (hρ : ρ.trace = 1) :
    twoCopyAcceptance ρ = (1 + (ρ ^ 2).trace) / 2 := by
  rw [twoCopyAcceptance_eq_trace_powers, hρ, one_pow]

/-- The three tensor factors in an explicit order. -/
def threeCopies (ρ : Matrix I I ℂ) : Matrix (I × I × I) (I × I × I) ℂ :=
  ρ ⊗ₖ (ρ ⊗ₖ ρ)

private theorem trace_copy_permutation (ρ : Matrix I I ℂ) (σ : I × I × I → I × I × I) :
    (threeCopies ρ * permMatrix σ).trace =
      ∑ p, ρ p.1 (σ p).1 * (ρ p.2.1 (σ p).2.1 * ρ p.2.2 (σ p).2.2) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_eq_single (σ p)]
  · simp [threeCopies, permMatrix]
  · intro q hq
    simp [permMatrix, hq]

/-- The trace contribution of the forward three-cycle is the third
matrix moment. -/
theorem trace_three_cycle (ρ : Matrix I I ℂ) :
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.1, p.2.2, p.1))).trace =
      (ρ ^ 3).trace := by
  rw [trace_copy_permutation, Fintype.sum_prod_type, pow_succ, pow_two]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The inverse cycle contributes the same third matrix moment. -/
theorem trace_inverse_three_cycle (ρ : Matrix I I ℂ) :
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.2, p.1, p.2.1))).trace =
      (ρ ^ 3).trace := by
  rw [← trace_three_cycle, trace_copy_permutation, trace_copy_permutation]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem trace_swap_first_two (ρ : Matrix I I ℂ) :
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.1, p.1, p.2.2))).trace =
      (ρ ^ 2).trace * ρ.trace := by
  rw [trace_copy_permutation, pow_two]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem trace_swap_last_two (ρ : Matrix I I ℂ) :
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.1, p.2.2, p.2.1))).trace =
      (ρ ^ 2).trace * ρ.trace := by
  rw [trace_copy_permutation, pow_two, mul_comm]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.mul_sum]

private theorem trace_swap_endpoints (ρ : Matrix I I ℂ) :
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.2, p.2.1, p.1))).trace =
      (ρ ^ 2).trace * ρ.trace := by
  rw [trace_copy_permutation, pow_two]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The three-copy average over the identity, three transpositions,
and two three-cycles. -/
noncomputable def threeCopyAcceptance (ρ : Matrix I I ℂ) : ℂ :=
  ((threeCopies ρ).trace +
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.1, p.1, p.2.2))).trace +
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.1, p.2.2, p.2.1))).trace +
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.2, p.2.1, p.1))).trace +
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.1, p.2.2, p.1))).trace +
    (threeCopies ρ * permMatrix (fun p : I × I × I => (p.2.2, p.1, p.2.1))).trace) / 6

/-- Theorem 2.2 at three copies, with trace weights for the three
cycle types of the symmetric group. -/
theorem threeCopyAcceptance_eq_trace_powers (ρ : Matrix I I ℂ) :
    threeCopyAcceptance ρ =
      (ρ.trace ^ 3 + 3 * ρ.trace * (ρ ^ 2).trace + 2 * (ρ ^ 3).trace) / 6 := by
  rw [threeCopyAcceptance, trace_swap_first_two, trace_swap_last_two, trace_swap_endpoints,
    trace_three_cycle, trace_inverse_three_cycle, threeCopies, Matrix.trace_kronecker,
    Matrix.trace_kronecker]
  ring

end QatlibQuantumEntanglement.Papers.CycleIndex22
