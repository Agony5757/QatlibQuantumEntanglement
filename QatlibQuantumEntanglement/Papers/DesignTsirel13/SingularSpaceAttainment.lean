module

public import QatlibQuantumEntanglement.Papers.InvTsirel14.SpectralBellBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient singular-space Tsirelson saturation

The constructive direction of Theorem 2 in arXiv:1306.3805v2,
Eqs. (8)–(9) and (11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DesignTsirel13

open Matrix
open QatlibQuantumEntanglement.Papers.InvTsirel14
open scoped Matrix.Norms.L2Operator

variable {I J D K : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype K]
  [DecidableEq I] [DecidableEq J]

/-- The Alice and Bob vector arrays in the source saturation construction. -/
noncomputable def alice (V : Matrix I D ℝ) (α : Matrix D K ℝ) : I → K → ℝ := V * α

/-- The Bob array with its rectangular setting-count factor. -/
noncomputable def bob (W : Matrix J D ℝ) (α : Matrix D K ℝ) : J → K → ℝ :=
  Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I) • (W * α)

omit [DecidableEq I] [DecidableEq J] in
private theorem gain_mul_card [Nonempty I] :
    Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I) * Fintype.card I =
      Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) := by
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  have hs := Real.sq_sqrt hI.le
  have hne := (Real.sqrt_pos_of_pos hI).ne'
  field_simp
  rw [hs]

omit [DecidableEq I] in
/-- The actual maximal-singular column relation yields the upper
bound as the exact score when the chosen Alice rows are normalized. -/
theorem value_attains [Nonempty I] (g : Matrix I J ℝ) (V : Matrix I D ℝ) (W : Matrix J D ℝ)
    (α : Matrix D K ℝ) (hG : g * W = ‖g‖ • V)
    (hu : ∀ i, ∑ k, alice V α i k ^ 2 = 1) :
    value g (alice V α) (bob (I := I) W α) =
      ‖g‖ * Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) := by
  let scale := Real.sqrt ((Fintype.card J : ℝ) / Fintype.card I)
  have hprod : g * (scale • (W * α)) = (scale * ‖g‖) • (V * α) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hG, Matrix.smul_mul, smul_smul]
  have hcols (k : K) (i : I) :
      (g *ᵥ fun j => bob (I := I) W α j k) i = (scale * ‖g‖) * alice V α i k := by
    change (g * (scale • (W * α))) i k = _
    rw [hprod]
    rfl
  rw [value_eq_of_column_gain g _ _ _ hu hcols]
  rw [mul_comm scale, mul_assoc, gain_mul_card]

/-- The source normalization criterion supplies valid vectors of
both parties and realizes the same upper and lower value. -/
theorem optimal_among_vectors [Nonempty I] (g : Matrix I J ℝ) (V : Matrix I D ℝ) (W : Matrix J D ℝ)
    (α : Matrix D K ℝ) (hG : g * W = ‖g‖ • V)
    (hu : ∀ i, ∑ k, alice V α i k ^ 2 = 1)
    (hv : ∀ j, ∑ k, bob (I := I) W α j k ^ 2 = 1) :
    (∀ i, ∑ k, alice V α i k ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, bob (I := I) W α j k ^ 2 ≤ 1) ∧
      ∀ (u : I → K → ℝ) (v : J → K → ℝ),
        (∀ i, ∑ k, u i k ^ 2 ≤ 1) → (∀ j, ∑ k, v j k ^ 2 ≤ 1) →
        value g u v ≤ value g (alice V α) (bob (I := I) W α) := by
  refine ⟨fun i => (hu i).le, fun j => (hv j).le, ?_⟩
  intro u v hU hV
  rw [value_attains g V W α hG hu]
  exact (le_abs_self _).trans (abs_value_le_spectral g u v hU hV)

end QatlibQuantumEntanglement.Papers.DesignTsirel13
