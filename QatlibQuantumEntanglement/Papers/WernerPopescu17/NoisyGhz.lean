module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginals and the NPT threshold of noisy GHZ states

Nayak, Sudha, Usha Devi and Rajagopal, arXiv:1712.00746v1,
Eqs. (9)–(12) and the threshold in §III. A label embedding into the
larger factor includes the repeated computational label on N−1 sites.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WernerPopescu17

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The entries of the noisy GHZ state in the one-site versus remaining-sites
cut. The GHZ term has a uniform coefficient on its d supported labels. -/
noncomputable def noisyGhz (f : A ↪ B) (x : ℝ) : Matrix (A × B) (A × B) ℂ :=
  fun p q => (if p = q then (((1 - x) / Fintype.card (A × B) : ℝ) : ℂ) else 0) +
    (if f p.1 = p.2 ∧ f q.1 = q.2 then ((x / Fintype.card A : ℝ) : ℂ) else 0)

/-- The right marginal has the two diagonal values of Eqs. (11)–(12).
The rank-d support of the GHZ contribution is the range of its repeated label. -/
theorem right_marginal_apply [Nonempty A] [Nonempty B] (f : A ↪ B) (x : ℝ) (b c : B) :
    ∑ a : A, noisyGhz f x (a, b) (a, c) =
      (if b = c then (((1 - x) / Fintype.card B : ℝ) : ℂ) else 0) +
        (if b = c ∧ b ∈ Set.range f then ((x / Fintype.card A : ℝ) : ℂ) else 0) := by
  classical
  by_cases hbc : b = c
  · subst c
    have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
    unfold noisyGhz
    rw [Finset.sum_add_distrib]
    have hA' : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast hA
    have hB' : (Fintype.card B : ℂ) ≠ 0 := by positivity
    have hwhite : (Fintype.card A : ℂ) * ((1 - x) / (Fintype.card A * Fintype.card B)) =
        (1 - x) / Fintype.card B := by field_simp
    by_cases h : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := h
      simp [f.injective.eq_iff, hwhite]
    · have hnone : ∀ a : A, f a ≠ b := fun a ha => h ⟨a, ha⟩
      simp [hnone, h, hwhite]
  · have hn : ∀ a : A, ¬(f a = b ∧ f a = c) :=
      fun a h => hbc (h.1.symm.trans h.2)
    simp [noisyGhz, hbc, hn]

private theorem partialTranspose_antisymmetric_score
    (f : A ↪ B) (x : ℝ) {i j : A} (hij : i ≠ j) :
    let sub : Bool → A × B := fun b => if b then (j, f i) else (i, f j)
    let v : Bool → ℂ := fun b => if b then -1 else 1
    star v ⬝ᵥ (((partialTransposeRef (noisyGhz f x)).submatrix sub sub) *ᵥ v) =
      ((2 * ((1 - x) / Fintype.card (A × B) - x / Fintype.card A) : ℝ) : ℂ) := by
  have hji : j ≠ i := Ne.symm hij
  have hfij : f i ≠ f j := fun h => hij (f.injective h)
  have hfji : f j ≠ f i := Ne.symm hfij
  simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    noisyGhz, hij, hji, hfij, hfji]
  ring

/-- For any two distinct GHZ labels, PPT implies the threshold
1 / (d^(N−1) + 1) when the second factor has dimension d^(N−1). -/
theorem weight_le_of_ppt [Nonempty A] [Nonempty B] (f : A ↪ B) (x : ℝ)
    {i j : A} (hij : i ≠ j) (h : (partialTransposeRef (noisyGhz f x)).PosSemidef) :
    x ≤ 1 / (Fintype.card B + 1 : ℝ) := by
  let sub : Bool → A × B := fun b => if b then (j, f i) else (i, f j)
  let v : Bool → ℂ := fun b => if b then -1 else 1
  have hpos := (h.submatrix sub).dotProduct_mulVec_nonneg v
  change 0 ≤ star v ⬝ᵥ (((partialTransposeRef (noisyGhz f x)).submatrix sub sub) *ᵥ v) at hpos
  have hs := partialTranspose_antisymmetric_score f x hij
  change star v ⬝ᵥ (((partialTransposeRef (noisyGhz f x)).submatrix sub sub) *ᵥ v) = _ at hs
  rw [hs, Complex.zero_le_real] at hpos
  have hA : 0 < (Fintype.card A : ℝ) := by positivity
  have hB : 0 < (Fintype.card B : ℝ) := by positivity
  have hineq : x / Fintype.card A ≤ (1 - x) / (Fintype.card A * Fintype.card B) := by
    rw [Fintype.card_prod, Nat.cast_mul] at hpos
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hineq hA.le
  have hleft : x / Fintype.card A * Fintype.card A = x := div_mul_cancel₀ _ hA.ne'
  have hright :
      (1 - x) / (Fintype.card A * Fintype.card B) * (Fintype.card A : ℝ) =
        (1 - x) / Fintype.card B := by field_simp
  rw [hleft, hright] at hscaled
  have hmul := (le_div_iff₀ hB).mp hscaled
  apply (le_div_iff₀ (by positivity : 0 < (Fintype.card B + 1 : ℝ))).mpr
  linarith

end QatlibQuantumEntanglement.Papers.WernerPopescu17
