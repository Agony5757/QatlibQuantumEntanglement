module

public import QatlibQuantumEntanglement.Papers.WitSurvey14.FlipWitness
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The coincidence identity for conical measurement designs

Siudzińska, arXiv:2411.07065v4, Eqs. (7), (9)–(13) and (19)–(22).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EquiFrame24

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.WitSurvey14
open scoped Kronecker

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Equation (10), with the measurement and outcome indices flattened into K. -/
def coincidence (P : K → Matrix I I ℂ) (ρ : Matrix I I ℂ) : ℂ :=
  ∑ k, (ρ * P k).trace ^ 2

/-- Equation (11) follows directly from the conical two-design moment
operator and the trace-one constraint. -/
theorem coincidence_eq_purity_of_conical_design [DecidableEq I]
    (P : K → Matrix I I ℂ) (ρ : Matrix I I ℂ) (hρ : ρ.trace = 1) (μ S : ℂ)
    (hdesign : (∑ k, P k ⊗ₖ P k) =
      (μ - S / (Fintype.card I : ℂ)) • 1 + S •
        QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := I)) :
    coincidence P ρ = S * ((ρ * ρ).trace - 1 / (Fintype.card I : ℂ)) + μ := by
  have hsum : coincidence P ρ = ((ρ ⊗ₖ ρ) * ∑ k, P k ⊗ₖ P k).trace := by
    simp only [coincidence, Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, pow_two]
  rw [hsum, hdesign, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one, Matrix.trace_kronecker, hρ,
    Matrix.trace_mul_comm (ρ ⊗ₖ ρ), flip_trace_kronecker, smul_eq_mul, smul_eq_mul]
  ring

/-- The variance expression in (21) is nonnegative on every coefficient
block, including the degenerate empty block. -/
theorem block_variation_nonneg (r : K → ℝ) :
    0 ≤ (Fintype.card K : ℝ) * (∑ k, r k ^ 2) - (∑ k, r k) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : K => (1 : ℝ)) r
  exact sub_nonneg.mpr (by simpa using hcs)

/-- The monotonic sums step in Eq. (22). A partial collection of
nonnegative block energies has no more centered coincidence than the full collection. -/
theorem partial_centered_coincidence_le {F : Type*} [Fintype F]
    (selected : Finset F) (energy : F → ℝ) (henergy : ∀ i, 0 ≤ energy i)
    (S μ : ℝ) (hS : 0 ≤ S) :
    S * (∑ i ∈ selected, energy i) + μ ≤ S * (∑ i, energy i) + μ := by
  have hsum : (∑ i ∈ selected, energy i) ≤ ∑ i, energy i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => henergy i)
  exact add_le_add (mul_le_mul_of_nonneg_left hsum hS) le_rfl

end QatlibQuantumEntanglement.Papers.EquiFrame24
