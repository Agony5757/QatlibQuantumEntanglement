module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-order adaptive separable measurement

ArXiv:2604.11910v2, Eq. (4). The two histories are averaged and
then grouped by the exclusive-or of the local outcomes.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SepMeasureNet26

open Matrix
open scoped Kronecker ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The mean of the two adaptive measurement branches. The first argument
of each conditional array is the earlier outcome. -/
noncomputable def jointEffect
    (A : Bool → Matrix I I ℂ) (B : Bool → Matrix J J ℂ)
    (Aafter : Bool → Bool → Matrix I I ℂ) (Bafter : Bool → Bool → Matrix J J ℂ)
    (a b : Bool) : Matrix (I × J) (I × J) ℂ :=
  (1 / 2 : ℝ) • ((A a ⊗ₖ Bafter a b) + (Aafter b a ⊗ₖ B b))

omit [DecidableEq I] [DecidableEq J] in
/-- Positivity holds separately for each branch before outcome grouping. -/
theorem jointEffect_pos
    (A : Bool → Matrix I I ℂ) (B : Bool → Matrix J J ℂ)
    (Aafter : Bool → Bool → Matrix I I ℂ) (Bafter : Bool → Bool → Matrix J J ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hB : ∀ b, (B b).PosSemidef)
    (hAa : ∀ b a, (Aafter b a).PosSemidef) (hBa : ∀ a b, (Bafter a b).PosSemidef)
    (a b : Bool) :
    (jointEffect A B Aafter Bafter a b).PosSemidef := by
  apply ((hA a).kronecker (hBa a b) |>.add ((hAa b a).kronecker (hB b))).smul
  norm_num

/-- Combining the two pairs of local outcomes with the same parity gives
the actual two central measurement effects. -/
noncomputable def parityEffect
    (A : Bool → Matrix I I ℂ) (B : Bool → Matrix J J ℂ)
    (Aafter : Bool → Bool → Matrix I I ℂ) (Bafter : Bool → Bool → Matrix J J ℂ)
    (outcome : Bool) : Matrix (I × J) (I × J) ℂ :=
  jointEffect A B Aafter Bafter false outcome +
    jointEffect A B Aafter Bafter true (!outcome)

/-- The parity measurement preserves positivity and is complete when
each local and conditional measurement is complete. -/
theorem parityMeasurement
    (A : Bool → Matrix I I ℂ) (B : Bool → Matrix J J ℂ)
    (Aafter : Bool → Bool → Matrix I I ℂ) (Bafter : Bool → Bool → Matrix J J ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hB : ∀ b, (B b).PosSemidef)
    (hAa : ∀ b a, (Aafter b a).PosSemidef) (hBa : ∀ a b, (Bafter a b).PosSemidef)
    (sA : A false + A true = 1) (sB : B false + B true = 1)
    (sAa : ∀ b, Aafter b false + Aafter b true = 1)
    (sBa : ∀ a, Bafter a false + Bafter a true = 1) :
    (∀ v, (parityEffect A B Aafter Bafter v).PosSemidef) ∧
    parityEffect A B Aafter Bafter false + parityEffect A B Aafter Bafter true = 1 := by
  refine ⟨fun v => (jointEffect_pos A B Aafter Bafter hA hB hAa hBa _ _).add
    (jointEffect_pos A B Aafter Bafter hA hB hAa hBa _ _), ?_⟩
  have hleft :
      ((A false ⊗ₖ Bafter false false) + (A false ⊗ₖ Bafter false true)) +
      ((A true ⊗ₖ Bafter true false) + (A true ⊗ₖ Bafter true true)) = 1 := by
    rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, sBa false, sBa true,
      ← Matrix.add_kronecker, sA, Matrix.one_kronecker_one]
  have hright :
      ((Aafter false false ⊗ₖ B false) + (Aafter false true ⊗ₖ B false)) +
      ((Aafter true false ⊗ₖ B true) + (Aafter true true ⊗ₖ B true)) = 1 := by
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, sAa false, sAa true,
      ← Matrix.kronecker_add, sB, Matrix.one_kronecker_one]
  simp only [parityEffect, jointEffect, Bool.not_false, Bool.not_true]
  convert congrArg (fun M : Matrix (I × J) (I × J) ℂ => (1 / 2 : ℝ) • M)
    (congrArg₂ (· + ·) hleft hright) using 1 <;> module

end QatlibQuantumEntanglement.Papers.SepMeasureNet26
