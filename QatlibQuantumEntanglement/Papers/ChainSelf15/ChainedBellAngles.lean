module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite chained Bell bounds and the ideal planar score

Šupić et al., arXiv:1511.09220v2, Eqs. (3), (6)–(8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChainSelf15

/-- The signed deterministic contribution of two neighboring Alice values
and the intervening Bob value. -/
noncomputable def edgeScore (a a' b : Bool) : ℝ :=
  ((if a then 1 else -1) + (if a' then 1 else -1)) * (if b then 1 else -1)

private theorem edge_le (a a' b : Bool) : edgeScore a a' b ≤ 2 := by
  cases a <;> cases a' <;> cases b <;> norm_num [edgeScore]

private theorem edge_zero (a a' b : Bool) (h : a ≠ a') : edgeScore a a' b = 0 := by
  cases a <;> cases a' <;> cases b <;> simp_all [edgeScore]

/-- Opposite endpoint signs force a vanishing edge, giving the claimed
chained deterministic upper bound. -/
theorem deterministic_chain_le (n : ℕ) (A : Fin (n + 1) → Bool) (B : Fin n → Bool)
    (h : A 0 ≠ A (Fin.last n)) :
    (∑ i : Fin n, edgeScore (A i.castSucc) (A i.succ) (B i)) ≤ 2 * n - 2 := by
  have hdiff : ∃ i : Fin n, A i.castSucc ≠ A i.succ := by
    by_contra hd
    push Not at hd
    have eqfirst (i : Fin (n + 1)) : A i = A 0 :=
      Fin.induction rfl (fun i ih => (hd i).symm.trans ih) i
    exact h (eqfirst (Fin.last n)).symm
  obtain ⟨j,hj⟩ := hdiff
  let term (i : Fin n) := edgeScore (A i.castSucc) (A i.succ) (B i)
  have hz : term j = 0 := edge_zero _ _ _ hj
  calc
    _ ≤ ∑ i : Fin n, (2 - if i = j then 2 else 0 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = j
      · subst i
        simpa [term] using hz.le
      · simpa [term, hi] using edge_le (A i.castSucc) (A i.succ) (B i)
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [mul_comm]

/-- The ideal even-Bell-state correlation of two source planar settings. -/
noncomputable def planeCorrelation (a b : ℝ) : ℝ :=
  QatlibQuantumEntanglement.Papers.FullBloch25.correlation
    ![Real.sin a, 0, Real.cos a] ![Real.sin b, 0, Real.cos b]

/-- The ideal correlation uses the cosine of the difference. -/
theorem planeCorrelation_eq (a b : ℝ) : planeCorrelation a b = Real.cos (a - b) := by
  rw [planeCorrelation, QatlibQuantumEntanglement.Papers.FullBloch25.correlation_eq, Real.cos_sub]
  norm_num
  ring

/-- The planar chained implementation using equal angular increments. -/
noncomputable def planeScore (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ i : Fin n, (
    planeCorrelation ((2 * i.val : ℝ) * δ) ((2 * i.val + 1 : ℝ) * δ) +
    planeCorrelation ((2 * i.val + 2 : ℝ) * δ) ((2 * i.val + 1 : ℝ) * δ))

/-- Every neighboring term of the planar implementation has the same signed
cosine value, giving the reported ideal score for the source angle. -/
theorem planeScore_eq (n : ℕ) (δ : ℝ) : planeScore n δ = 2 * n * Real.cos δ := by
  have h (i : Fin n) :
      planeCorrelation ((2 * i.val : ℝ) * δ) ((2 * i.val + 1 : ℝ) * δ) +
      planeCorrelation ((2 * i.val + 2 : ℝ) * δ) ((2 * i.val + 1 : ℝ) * δ) =
      2 * Real.cos δ := by
    rw [planeCorrelation_eq, planeCorrelation_eq]
    have h₀ : (2 * i.val : ℝ) * δ - (2 * i.val + 1) * δ = -δ := by ring
    have h₁ : (2 * i.val + 2 : ℝ) * δ - (2 * i.val + 1) * δ = δ := by ring
    rw [h₀, h₁, Real.cos_neg]
    ring
  unfold planeScore
  simp_rw [h]
  simp
  ring

/-- The chosen closing Alice setting is minus the first planar Bloch setting. -/
theorem plane_closes (n : ℕ) (h : n ≠ 0) :
    let a : ℝ := (2 * n : ℝ) * (Real.pi / (2 * n))
    ![Real.sin a, 0, Real.cos a] = -(![Real.sin 0, 0, Real.cos 0] : Fin 3 → ℝ) := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast h
  have ha : (2 * n : ℝ) * (Real.pi / (2 * n)) = Real.pi := by field_simp
  dsimp only
  rw [ha]
  ext j
  fin_cases j <;> norm_num

end QatlibQuantumEntanglement.Papers.ChainSelf15
