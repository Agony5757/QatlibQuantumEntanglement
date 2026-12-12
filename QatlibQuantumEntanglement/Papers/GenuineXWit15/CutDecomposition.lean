module

public import QatlibQuantumEntanglement.Concepts.Separability.XBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decomposition of an X-shaped witness at a qubit cut

Han and Kye, arXiv:1510.03620v2, Theorem 3.3, (vi)⇒(iv) at a qubit cut.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GenuineXWit15

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open scoped ComplexOrder

variable {B : Type*} [Fintype B] [DecidableEq B]

private theorem pair_budget {r s d e : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (h : d + e ≤ r + s) :
    max 0 (e - s) ≤ r ∧ d - max 0 (d - r) ≤ r - max 0 (e - s) := by
  rcases le_total d r with hd' | hd'
  · rw [max_eq_left (sub_nonpos.mpr hd')]
    rcases le_total e s with he' | he'
    · rw [max_eq_left (sub_nonpos.mpr he')]
      exact ⟨hr, by simpa using hd'⟩
    · rw [max_eq_right (sub_nonneg.mpr he')]
      constructor <;> linarith
  · have he' : e ≤ s := by linarith
    rw [max_eq_right (sub_nonneg.mpr hd'), max_eq_left (sub_nonpos.mpr he')]
    constructor <;> linarith

private theorem ratio_mul_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / y * y = x := by
  by_cases hy : y = 0
  · have hx0 : x = 0 := le_antisymm (hy ▸ hxy) hx
    simp [hy, hx0]
  · exact div_mul_cancel₀ _ hy

/-- The pairwise condition of Theorem 3.3 gives a positive-plus-transposed
positive representation at a cut with one qubit on the transposed side. -/
theorem xState_decomposable_of_pair_budget (e : B ≃ B) (he : Function.Involutive e)
    (a d : B → ℝ) (z : B → ℂ)
    (ha : ∀ b, 0 ≤ a b) (hd : ∀ b, 0 ≤ d b)
    (hbudget : ∀ b, ‖z b‖ + ‖z (e b)‖ ≤
      Real.sqrt (a b * d b) + Real.sqrt (a (e b) * d (e b))) :
    ∃ P Q : Matrix (Fin 2 × B) (Fin 2 × B) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      xState e a d z = P + partialTransposeRef Q := by
  let r b := Real.sqrt (a b * d b)
  let s b := ‖z b‖
  let w b := max 0 (s b - r b)
  let f b := w (e b) / r b
  let g b := w b / s b
  have hr (b : B) : 0 ≤ r b := Real.sqrt_nonneg _
  have hs (b : B) : 0 ≤ s b := norm_nonneg _
  have hw (b : B) : 0 ≤ w b := le_max_left _ _
  have hw_s (b : B) : w b ≤ s b :=
    max_le (hs b) (sub_le_self _ (hr b))
  have hpair (b : B) : w (e b) ≤ r b ∧ s b - w b ≤ r b - w (e b) :=
    pair_budget (hr b) (hs b) (hbudget b)
  have hf (b : B) : 0 ≤ f b := div_nonneg (hw (e b)) (hr b)
  have hg (b : B) : 0 ≤ g b := div_nonneg (hw b) (hs b)
  have hf1 (b : B) : f b ≤ 1 := div_le_one_of_le₀ (hpair b).1 (hr b)
  have hg1 (b : B) : g b ≤ 1 := div_le_one_of_le₀ (hw_s b) (hs b)
  have hfr (b : B) : f b * r b = w (e b) := ratio_mul_of_le (hw (e b)) (hpair b).1
  have hgs (b : B) : g b * s b = w b := ratio_mul_of_le (hw b) (hw_s b)
  let P := xState e (fun b => (1 - f b) * a b) (fun b => (1 - f b) * d b)
    (fun b => ((1 - g b : ℝ) : ℂ) * z b)
  let Q := xState e (fun b => f b * a b) (fun b => f b * d b)
    (fun b => star ((g (e b) : ℂ) * z (e b)))
  have hr2 (b : B) : r b ^ 2 = a b * d b := Real.sq_sqrt (mul_nonneg (ha b) (hd b))
  have hn (t : ℝ) (y : ℂ) (ht : 0 ≤ t) :
      ‖(t : ℂ) * y‖ = t * ‖y‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hP : P.PosSemidef := by
    dsimp only [P]
    rw [xState_posSemidef_iff]
    intro b
    have hfn := sub_nonneg.mpr (hf1 b)
    have hgn := sub_nonneg.mpr (hg1 b)
    refine ⟨mul_nonneg hfn (ha b), mul_nonneg hfn (hd b), ?_⟩
    have hcap : (1 - g b) * s b ≤ (1 - f b) * r b := by
      linarith only [(hpair b).2, hfr b, hgs b]
    have hsq := pow_le_pow_left₀ (mul_nonneg hgn (hs b)) hcap 2
    rw [← Complex.sq_norm, hn _ _ hgn]
    change ((1 - g b) * s b) ^ 2 ≤ ((1 - f b) * a b) * ((1 - f b) * d b)
    nlinarith only [hsq, congrArg (fun x => (1 - f b) ^ 2 * x) (hr2 b)]
  have hQ : Q.PosSemidef := by
    dsimp only [Q]
    rw [xState_posSemidef_iff]
    intro b
    refine ⟨mul_nonneg (hf b) (ha b), mul_nonneg (hf b) (hd b), ?_⟩
    have hcap : g (e b) * s (e b) = f b * r b := (hgs (e b)).trans (hfr b).symm
    have hsq := congrArg (fun x : ℝ => x ^ 2) hcap
    rw [← Complex.sq_norm, norm_star, hn _ _ (hg (e b))]
    change (g (e b) * s (e b)) ^ 2 ≤ (f b * a b) * (f b * d b)
    nlinarith only [hsq, congrArg (fun x => f b ^ 2 * x) (hr2 b)]
  refine ⟨P, Q, hP, hQ, ?_⟩
  unfold Q
  rw [partialTranspose_xState e he]
  unfold P
  have hsymm (b : B) : e.symm b = e b := e.symm_apply_eq.mpr (he b).symm
  ext ⟨i,b⟩ ⟨j,c⟩
  fin_cases i <;> fin_cases j <;>
    simp [xState, pairedLabel, pairBlock, Matrix.blockDiagonal_apply, Matrix.submatrix_apply,
      star_mul]
  all_goals
    split <;> simp_all
    all_goals
      first | (rw [he (e c)]; ring) | ring

end QatlibQuantumEntanglement.Papers.GenuineXWit15
