module

public import QatlibQuantumEntanglement.Papers.NessBell20.XStateChshParameters
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Elegant Bell grouped correlations and their quadratic constraint

Hu et al., arXiv:2412.06345v2, Eqs. (8)–(11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ElegantBound24

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three signed sums of Bob's four spatial directions in Eq. (9). -/
def groups (b₁ b₂ b₃ b₄ : E) : Fin 3 → E :=
  ![b₁ + b₂ - b₃ - b₄, b₁ - b₂ + b₃ - b₄, b₁ - b₂ - b₃ + b₄]

/-- The fourth Hadamard row is the all-positive sum. The four
rows preserve four times the total squared norm. -/
theorem group_energy (b₁ b₂ b₃ b₄ : E) :
    (∑ i, ‖groups b₁ b₂ b₃ b₄ i‖ ^ 2) + ‖b₁ + b₂ + b₃ + b₄‖ ^ 2 =
      4 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2 + ‖b₄‖ ^ 2) := by
  simp only [Fin.sum_univ_three]
  change ‖b₁ + b₂ - b₃ - b₄‖ ^ 2 + ‖b₁ - b₂ + b₃ - b₄‖ ^ 2 +
    ‖b₁ - b₂ - b₃ + b₄‖ ^ 2 + ‖b₁ + b₂ + b₃ + b₄‖ ^ 2 =
      4 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2 + ‖b₄‖ ^ 2)
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

/-- Four unit directions give grouped energy at most sixteen. -/
theorem group_energy_le (b₁ b₂ b₃ b₄ : E)
    (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1) (h₄ : ‖b₄‖ = 1) :
    (∑ i, ‖groups b₁ b₂ b₃ b₄ i‖ ^ 2) ≤ 16 := by
  have h := group_energy b₁ b₂ b₃ b₄
  rw [h₁, h₂, h₃, h₄] at h
  linarith [sq_nonneg ‖b₁ + b₂ + b₃ + b₄‖]

/-- A verified bound on each individual pairing yields the stated
quadratic Cauchy–Schwarz bound. The admissibility of the three pairing
coefficients is an explicit hypothesis. -/
theorem score_le_of_pairing_bounds (b₁ b₂ b₃ b₄ : E) (lam z : Fin 3 → ℝ)
    (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1) (h₄ : ‖b₄‖ = 1)
    (hlam : ∀ i, 0 ≤ lam i) (hz : ∀ i, z i ≤ lam i * ‖groups b₁ b₂ b₃ b₄ i‖) :
    (∑ i, z i) ≤ 4 * Real.sqrt (∑ i, lam i ^ 2) := by
  have hs : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (lam i)
  have ht : 0 ≤ ∑ i, lam i * ‖groups b₁ b₂ b₃ b₄ i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => hz i).trans ?_
  apply (sq_le_sq₀ ht (by positivity)).mp
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lam
    (fun i => ‖groups b₁ b₂ b₃ b₄ i‖)
  calc
    _ ≤ (∑ i, lam i ^ 2) * ∑ i, ‖groups b₁ b₂ b₃ b₄ i‖ ^ 2 := hc
    _ ≤ (∑ i, lam i ^ 2) * 16 :=
      mul_le_mul_of_nonneg_left (group_energy_le b₁ b₂ b₃ b₄ h₁ h₂ h₃ h₄) hs
    _ = _ := by rw [mul_pow, Real.sq_sqrt hs]; ring

/-- An anisotropic rank-one correlation can put all of its score into
the second group. Assigning the second singular value zero to that
group fails for these allowed unit directions in the first inequality of Eq. (9). -/
theorem ordered_coefficient_counterexample :
    let b₁ : ℝ := 1
    let b₂ : ℝ := -1
    let b₃ : ℝ := 1
    let b₄ : ℝ := -1
    let q := groups b₁ b₂ b₃ b₄
    let lam : Fin 3 → ℝ := ![1,0,0]
    (∑ i, lam i * ‖q i‖) = 0 ∧ q 1 = 4 := by
  norm_num [Fin.sum_univ_three, groups]

section RankOneState

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped ComplexOrder

/-- A normalized rank-one Cartesian correlation is realized by an actual
two-qubit density with all six real X-state parameters equal to 1/4. -/
theorem rank_one_state :
    let ρ := NessBell20.density (1/4) (1/4) (1/4) (1/4) (1/4) (1/4)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ x y, NessBell20.correlation (1/4) (1/4) (1/4) (1/4) (1/4) (1/4) x y = x 0 * y 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold NessBell20.density
    rw [xState_posSemidef_iff]
    intro j
    fin_cases j <;> norm_num [Complex.normSq]
  · norm_num [NessBell20.density, xState, pairedLabel, pairBlock, Matrix.trace,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.blockDiagonal_apply,
      Matrix.submatrix_apply, Equiv.swap_apply_def]
  · intro x y
    rw [NessBell20.correlation_eq]
    ring

/-- The score of the explicit rank-one state is four for the chosen
directions, although the first weighted expression in Eq. (9) is zero. -/
theorem rank_one_state_ordered_coefficient_failure :
    let e : Fin 3 → ℝ := ![1,0,0]
    let c := NessBell20.correlation (1/4) (1/4) (1/4) (1/4) (1/4) (1/4) e
    let z₁ := c e + c (-e) - c e - c (-e)
    let z₂ := c e - c (-e) + c e - c (-e)
    let z₃ := c e - c (-e) - c e + c (-e)
    let g := groups (1 : ℝ) (-1) 1 (-1)
    let lam : Fin 3 → ℝ := ![1,0,0]
    z₁ + z₂ + z₃ = 4 ∧ (∑ i, lam i * ‖g i‖) = 0 := by
  have h := rank_one_state
  dsimp only at h ⊢
  constructor
  · simp only [h.2.2, Matrix.cons_val_zero, Pi.neg_apply, one_mul]
    norm_num
  · exact ordered_coefficient_counterexample.1

end RankOneState

end QatlibQuantumEntanglement.Papers.ElegantBound24
