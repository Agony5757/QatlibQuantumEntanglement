module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasisPpt
public import QatlibQuantumEntanglement.Papers.BoundWit24.GHZEntries

/-!
# Partial transposes of three-qubit GHZ-diagonal states

The single-qubit partial transposes of Eq. (1) have a two-by-two block
criterion. The Kay family from Eq. (7) is a trace-one positive state
with positive partial transposes for a ≥ 2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundWit24

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

private def flipBit : Bool ≃ Bool := Bool.involutive_not.toPerm

private theorem flipPair_involutive : Function.Involutive flipPair := by
  rintro ⟨x, y⟩
  simp [flipPair]

/-- Positivity under the first single-qubit transpose. -/
theorem ghzMixture_partialTransposeA_posSemidef_iff (w : (Bool × Bool) → Bool → ℝ) :
    (partialTransposeRef (ghzMixture w)).PosSemidef ↔
      ∀ x y, |w (!x, !y) false - w (!x, !y) true| ≤ w (x, y) false + w (x, y) true := by
  rw [ghzMixture, partialTranspose_mixture_posSemidef_iff flipPair flipPair_involutive]
  exact Prod.forall

/-- Positivity under the second single-qubit transpose. -/
theorem ghzMixture_partialTransposeB_posSemidef_iff (w : (Bool × Bool) → Bool → ℝ) :
    (partialTransposeLowLeft (ghzMixture w)).PosSemidef ↔
      ∀ x y, |w (!x, y) false - w (!x, y) true| ≤ w (x, y) false + w (x, y) true :=
  partialTransposeLowLeft_mixture_posSemidef_iff flipBit Bool.involutive_not flipBit w

/-- Computational labels with the last two tensor legs interchanged. -/
def swapLowBits : Bool × (Bool × Bool) ≃ Bool × (Bool × Bool) :=
  Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm Bool Bool)

/-- Positivity under the third single-qubit transpose, in the reordered
basis with the third qubit ahead of the second. -/
theorem ghzMixture_partialTransposeC_posSemidef_iff (w : (Bool × Bool) → Bool → ℝ) :
    (partialTransposeLowLeft ((ghzMixture w).submatrix swapLowBits swapLowBits)).PosSemidef ↔
      ∀ x y, |w (x, !y) false - w (x, !y) true| ≤ w (x, y) false + w (x, y) true := by
  unfold ghzMixture swapLowBits
  rw [mixture_submatrix flipPair flipPair (Equiv.prodComm Bool Bool) (fun _ => rfl) w]
  change (partialTransposeLowLeft (ghzMixture (fun a => w a.swap))).PosSemidef ↔ _
  rw [ghzMixture_partialTransposeB_posSemidef_iff]
  exact ⟨fun h x y => h y x, fun h x y => h y x⟩

/-- Positive partial transposes across the three cuts of a three-qubit
GHZ-diagonal matrix. -/
def AllCutsPositive (X : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ) : Prop :=
  (partialTransposeRef X).PosSemidef ∧ (partialTransposeLowLeft X).PosSemidef ∧
    (partialTransposeLowLeft (X.submatrix swapLowBits swapLowBits)).PosSemidef

/-- The diagonal numerator for the pair indexed by the low bits in Eq. (7). -/
def kayDiagonal (a : ℝ) (p : Bool × Bool) : ℝ :=
  if p = (false, false) then a + 4 else a

/-- The antidiagonal numerator for the pair indexed by the low bits in Eq. (7). -/
def kayAntidiagonal (p : Bool × Bool) : ℝ :=
  if p = (true, false) then -2 else 2

/-- The spectral weights of the Kay matrix in its GHZ basis. -/
noncomputable def kayWeights (a : ℝ) (p : Bool × Bool) (s : Bool) : ℝ :=
  (kayDiagonal a p + if s then -kayAntidiagonal p else kayAntidiagonal p) / (8 + 8 * a)

/-- The Kay state in Eq. (7), in the computational basis. -/
noncomputable def kayMatrix (a : ℝ) : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ :=
  ghzMixture (kayWeights a)

private theorem kayWeights_sum (a : ℝ) (p : Bool × Bool) :
    kayWeights a p false + kayWeights a p true = 2 * kayDiagonal a p / (8 + 8 * a) := by
  simp only [kayWeights, Bool.false_eq_true, ite_false, ite_true, ← add_div]
  ring

private theorem kayWeights_sub (a : ℝ) (p : Bool × Bool) :
    kayWeights a p false - kayWeights a p true = 2 * kayAntidiagonal p / (8 + 8 * a) := by
  simp only [kayWeights, Bool.false_eq_true, ite_false, ite_true, ← sub_div]
  ring

/-- The Kay matrix has the diagonal and antidiagonal entries of Eq. (7). -/
theorem kayMatrix_pair_entry (a : ℝ) (p : Bool × Bool) (b c : Bool) :
    kayMatrix a (pairIndex flipPair p b) (pairIndex flipPair p c) =
      if b = c then ((kayDiagonal a p / (8 + 8 * a) : ℝ) : ℂ)
      else ((kayAntidiagonal p / (8 + 8 * a) : ℝ) : ℂ) := by
  unfold kayMatrix ghzMixture
  rw [mixture_pair_entry, kayWeights_sum, kayWeights_sub]
  split <;> congr 1 <;> ring

private theorem kayWeights_abs_sub (a : ℝ) (ha : -1 < a) (p : Bool × Bool) :
    |kayWeights a p false - kayWeights a p true| = 4 / (8 + 8 * a) := by
  rw [kayWeights_sub, abs_div, abs_of_pos (by linarith : 0 < 8 + 8 * a)]
  unfold kayAntidiagonal
  split <;> norm_num

private theorem kayWeights_bound (a : ℝ) (ha : 2 ≤ a) (p q : Bool × Bool) :
    |kayWeights a q false - kayWeights a q true| ≤ kayWeights a p false + kayWeights a p true := by
  rw [kayWeights_abs_sub a (by linarith), kayWeights_sum, div_le_div_iff_of_pos_right (by linarith)]
  unfold kayDiagonal
  split <;> linarith

/-- On the physical normalization branch, the Kay matrix has positive
partial transposes across all three bipartitions exactly for a ≥ 2. -/
theorem kayMatrix_allCutsPositive_iff (a : ℝ) (ha : -1 < a) :
    AllCutsPositive (kayMatrix a) ↔ 2 ≤ a := by
  unfold AllCutsPositive kayMatrix
  rw [ghzMixture_partialTransposeA_posSemidef_iff, ghzMixture_partialTransposeB_posSemidef_iff,
    ghzMixture_partialTransposeC_posSemidef_iff]
  constructor
  · rintro ⟨h, _, _⟩
    have hb := h false true
    rw [kayWeights_abs_sub a ha, kayWeights_sum, div_le_div_iff_of_pos_right (by linarith)] at hb
    have hd : kayDiagonal a (false, true) = a := by simp [kayDiagonal]
    rw [hd] at hb
    linarith
  · intro h
    exact ⟨fun _ _ => kayWeights_bound a h _ _, fun _ _ => kayWeights_bound a h _ _,
      fun _ _ => kayWeights_bound a h _ _⟩

/-- At a ≥ 2 the Kay family consists of positive semidefinite trace-one matrices. -/
theorem kayMatrix_density (a : ℝ) (ha : 2 ≤ a) :
    (kayMatrix a).PosSemidef ∧ (kayMatrix a).trace = 1 := by
  unfold kayMatrix ghzMixture
  rw [mixture_posSemidef_iff, mixture_trace]
  constructor
  · intro p s
    have hden : 0 < 8 + 8 * a := by linarith
    refine div_nonneg ?_ hden.le
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      unfold kayDiagonal kayAntidiagonal <;> split <;> split <;> linarith
  · have hden : 8 + 8 * a ≠ 0 := by linarith
    suffices h : (∑ p : Bool × Bool, ∑ s, kayWeights a p s) = 1 by exact_mod_cast h
    calc
      (∑ p : Bool × Bool, ∑ s, kayWeights a p s) =
          ∑ p : Bool × Bool, 2 * kayDiagonal a p / (8 + 8 * a) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Fintype.sum_bool, add_comm, kayWeights_sum]
      _ = 1 := by
        norm_num [Fintype.sum_prod_type, Fintype.sum_bool, kayDiagonal, ← add_div]
        field_simp
        ring

end QatlibQuantumEntanglement.Papers.BoundWit24
