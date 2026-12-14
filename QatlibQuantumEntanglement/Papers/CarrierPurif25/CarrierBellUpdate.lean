module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell-diagonal update and fidelity gain in carrier-assisted entanglement purification

ArXiv:2509.07514v5, Eqs. (6), (7), (10)–(11), and (13)–(14): the single-round update matrix `L`
for a Bell-diagonal state `q` with a Pauli carrier channel `p`, success probability `P_succ`,
exact fidelity-gain inequality Eq. (14), and two-round noiseless purification to `F = 1`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CarrierPurif25

open Matrix

/-- Eq. (13) unnormalized single-round CAEPP transition matrix `L` for a Pauli carrier channel
with probabilities `(p00, p01, p10, p11)`. -/
def updateMat (p00 p01 p10 p11 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => p00
    | 0, 3 => p01
    | 1, 0 => p01
    | 1, 3 => p00
    | 2, 1 => p11
    | 2, 2 => p10
    | 3, 1 => p10
    | 3, 2 => p11
    | _, _ => 0

/-- Success probability `P_succ = 1ᵀ L q` of Eq. (13). -/
def succProb (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ) : ℝ :=
  (q00 + q11) * (p00 + p01) + (q01 + q10) * (p10 + p11)

/-- Normalized output Bell-diagonal vector `q' = (1 / P_succ) L q` of Eq. (13). -/
noncomputable def updatedBell (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ) : Fin 4 → ℝ :=
  fun i => (updateMat p00 p01 p10 p11 *ᵥ ![q00, q01, q10, q11]) i /
    succProb p00 p01 p10 p11 q00 q01 q10 q11

/-- Sum of the four entries of `L q` equals the printed `P_succ` formula in Eq. (14). -/
theorem sum_updateMat_mulVec (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ) :
    ∑ i : Fin 4, (updateMat p00 p01 p10 p11 *ᵥ ![q00, q01, q10, q11]) i =
      succProb p00 p01 p10 p11 q00 q01 q10 q11 := by
  simp [updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- The updated Bell-diagonal weights sum to `1` whenever `P_succ ≠ 0`. -/
theorem updatedBell_sum_one (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ)
    (hP : succProb p00 p01 p10 p11 q00 q01 q10 q11 ≠ 0) :
    ∑ i : Fin 4, updatedBell p00 p01 p10 p11 q00 q01 q10 q11 i = 1 := by
  simp only [updatedBell, ← Finset.sum_div, sum_updateMat_mulVec]
  exact div_self hP

/-- Eq. (14) exact fidelity-gain condition: for `P_succ > 0`, the new fidelity `q'₀₀` strictly
exceeds `q₀₀` iff `(q₀₀ p₀₀ + q₁₁ p₀₁) / P_succ > q₀₀`. -/
theorem fidelity_gain_iff (p00 p01 p10 p11 q00 q01 q10 q11 : ℝ)
    (hP : 0 < succProb p00 p01 p10 p11 q00 q01 q10 q11) :
    q00 < updatedBell p00 p01 p10 p11 q00 q01 q10 q11 0 ↔
      q00 * succProb p00 p01 p10 p11 q00 q01 q10 q11 < q00 * p00 + q11 * p01 := by
  have h0 : (updateMat p00 p01 p10 p11 *ᵥ ![q00, q01, q10, q11]) 0 = q00 * p00 + q11 * p01 := by
    simp [updateMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  unfold updatedBell
  rw [h0, lt_div_iff₀ hP]

/-- Eq. (6) noiseless carrier specialization (without pre-processing, taking `p = (1, 0, 0, 0)` on
`(q₀₀, q₁₀, q₁₁, q₀₁)` with `q₀₁ ↔ q₁₁` swapped per Eq. (7)): one noiseless round gives
`(q₀₀ / (q₀₀ + q₀₁), q₀₁ / (q₀₀ + q₀₁), 0, 0)` and a second round after pre-processing reaches
fidelity `1`. -/
theorem noiseless_two_round_purification (q00 q01 : ℝ) (hq00 : 0 < q00) (hq01 : 0 ≤ q01) :
    let q1 := updatedBell 1 0 0 0 q00 0 0 q01
    q1 0 = q00 / (q00 + q01) ∧ q1 1 = q01 / (q00 + q01) ∧ q1 2 = 0 ∧ q1 3 = 0 ∧
      updatedBell 1 0 0 0 (q1 0) (q1 1) 0 0 0 = 1 := by
  have hsum : 0 < q00 + q01 := by linarith
  have hq1_0 : updatedBell 1 0 0 0 q00 0 0 q01 0 = q00 / (q00 + q01) := by
    simp [updatedBell, updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq1_1 : updatedBell 1 0 0 0 q00 0 0 q01 1 = q01 / (q00 + q01) := by
    simp [updatedBell, updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq1_2 : updatedBell 1 0 0 0 q00 0 0 q01 2 = 0 := by
    simp [updatedBell, updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq1_3 : updatedBell 1 0 0 0 q00 0 0 q01 3 = 0 := by
    simp [updatedBell, updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨hq1_0, hq1_1, hq1_2, hq1_3, ?_⟩
  rw [hq1_0]
  have hpos : 0 < q00 / (q00 + q01) := div_pos hq00 hsum
  simp [updatedBell, updateMat, succProb, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    ne_of_gt hpos]

/-- Eqs. (10)–(11) Pauli channel encoding/decoding permutation: swapping `p01` and `p11` maps
`(p00, 2/5 (1 - p00), 2/5 (1 - p00), 1/5 (1 - p00))` to
`(p00, 1/5 (1 - p00), 2/5 (1 - p00), 2/5 (1 - p00))` while preserving probability normalization. -/
theorem pauli_channel_perm_example (p00 : ℝ) :
    p00 + (2 / 5 : ℝ) * (1 - p00) + (2 / 5 : ℝ) * (1 - p00) + (1 / 5 : ℝ) * (1 - p00) = 1 ∧
      p00 + (1 / 5 : ℝ) * (1 - p00) + (2 / 5 : ℝ) * (1 - p00) + (2 / 5 : ℝ) * (1 - p00) = 1 := by
  constructor <;> ring

end QatlibQuantumEntanglement.Papers.CarrierPurif25
