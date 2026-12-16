module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flip witnesses and Werner normalization

Chruściński and Sarbicki, arXiv:1402.2413v1,
Examples 3.1–3.2 and Eqs. (3.4)–(3.9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitSurvey14

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair hiding flip
open scoped Kronecker ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "F" => QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := I)

/-- The flip exchanges the two indices of each vector entry. -/
theorem flip_mulVec (x : I × I → ℂ) : F *ᵥ x = fun i => x i.swap := by
  funext i
  have h (j : I × I) : i = j.swap ↔ j = i.swap :=
    Prod.swap_eq_iff_eq_swap.symm.trans eq_comm
  simp [Matrix.mulVec, dotProduct,
    QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, h, ite_mul]

private theorem flip_square : F * F = (1 : Matrix (I × I) (I × I) ℂ) := by
  ext i j
  change (F *ᵥ fun k => F k j) i = _
  rw [flip_mulVec]
  simp [QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, Matrix.one_apply,
    Prod.swap_inj]

private theorem trace_flip : (F).trace = (Fintype.card I : ℂ) := by
  have h (i j : I) : (i, j) = (j, i) ↔ j = i := by simp [eq_comm (a := i) (b := j)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip, Prod.swap_prod_mk, h]
  simp

/-- The flip trace identity for arbitrary product operators. -/
theorem flip_trace_kronecker (A B : Matrix I I ℂ) :
    (F * (A ⊗ₖ B)).trace = (A * B).trace := by
  change (∑ i : I × I, (F *ᵥ fun k => (A ⊗ₖ B) k i) i) = _
  simp only [flip_mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_comm

omit [DecidableEq I] in
private theorem product_norm_pairing (a b : I → ℂ) :
    (pureState a * pureState b).trace = (star a ⬝ᵥ b) * star (star a ⬝ᵥ b) := by
  simp only [pureState, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm a (star b), star_dotProduct (v := b) (w := a)]

/-- Eq. (3.5). The product expectation is the square of the overlap. -/
theorem flip_product_expectation (a b : I → ℂ) :
    (F * pureState (prodVec a b)).trace = (Complex.normSq (star a ⬝ᵥ b) : ℂ) := by
  rw [pureState_prodVec, flip_trace_kronecker, product_norm_pairing, Complex.star_def,
    Complex.mul_conj]

/-- An antisymmetric computational vector gives a negative direction. -/
theorem flip_not_posSemidef (i j : I) (hij : i ≠ j) : ¬ (F).PosSemidef := by
  let x : I × I → ℂ := Pi.single (i,j) 1 - Pi.single (j,i) 1
  have hne : x ≠ 0 := by
    apply Function.ne_iff.mpr
    exact ⟨(i,j), by simp [x, hij]⟩
  have hflip : F *ᵥ x = -x := by
    rw [flip_mulVec]
    ext ⟨a,b⟩
    simp [x, Pi.single_apply, Prod.mk.injEq, and_comm]
  intro h
  have hn := h.dotProduct_mulVec_nonneg x
  rw [hflip, dotProduct_neg] at hn
  have hp : 0 < star x ⬝ᵥ x := dotProduct_star_self_pos_iff.mpr hne
  exact (not_le_of_gt hp) (nonpos_of_neg_nonneg hn)

/-- The trace-one Werner mixture associated with Eq. (3.8). -/
noncomputable def wernerDensity (p : ℝ) : Matrix (I × I) (I × I) ℂ :=
  (↑(p / ((Fintype.card I : ℝ) * (Fintype.card I + 1))) : ℂ) • (1 + F) +
  (↑((1 - p) / ((Fintype.card I : ℝ) * (Fintype.card I - 1))) : ℂ) • (1 - F)

/-- The factors used in Eq. (3.8) give trace two. With trace-one
normalization the flip expectation in Eq. (3.9) is `2p-1`. -/
theorem werner_trace_and_flip (hd : 2 ≤ Fintype.card I) (p : ℝ) :
    (wernerDensity (I := I) p).trace = 1 ∧
      (wernerDensity p * F).trace = (↑(2 * p - 1) : ℂ) := by
  let d : ℝ := Fintype.card I
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd₀ : d ≠ 0 := by linarith
  have hdp : d + 1 ≠ 0 := by linarith
  have hdm : d - 1 ≠ 0 := by linarith
  have htr : (1 : Matrix (I × I) (I × I) ℂ).trace = (↑(d * d) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_prod]
    simp [d]
  have hf : (F).trace = (d : ℂ) := by simpa [d] using trace_flip (I := I)
  constructor
  · unfold wernerDensity
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
      htr, hf, smul_eq_mul, smul_eq_mul]
    change (↑(p / (d * (d + 1))) : ℂ) * (↑(d*d) + ↑d) +
      (↑((1-p) / (d * (d - 1))) : ℂ) * (↑(d*d) - ↑d) = 1
    have hreal : p / (d * (d + 1)) * (d*d + d) +
        (1-p) / (d * (d - 1)) * (d*d - d) = 1 := by
      field_simp [hd₀, hdp, hdm]
      ring
    exact_mod_cast hreal
  · unfold wernerDensity
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.one_mul, flip_square, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sub, htr, hf, smul_eq_mul, smul_eq_mul]
    change (↑(p / (d * (d + 1))) : ℂ) * (↑d + ↑(d*d)) +
      (↑((1-p) / (d * (d - 1))) : ℂ) * (↑d - ↑(d*d)) = ↑(2*p-1)
    have hreal : p / (d * (d + 1)) * (d + d*d) +
        (1-p) / (d * (d - 1)) * (d - d*d) = 2*p-1 := by
      field_simp [hd₀, hdp, hdm]
      ring
    exact_mod_cast hreal

/-- The coefficients printed in Eq. (3.8) give trace two and the
unscaled flip score printed in Eq. (3.9). -/
theorem literalWerner_trace_and_flip (hd : 2 ≤ Fintype.card I) (p : ℝ) :
    let ρ : Matrix (I × I) (I × I) ℂ := (2 : ℂ) • wernerDensity p
    ρ.trace = 2 ∧ (ρ * F).trace = (↑(2 * (2 * p - 1)) : ℂ) := by
  obtain ⟨htr, hf⟩ := werner_trace_and_flip hd p
  dsimp only
  rw [Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul, htr, hf, smul_eq_mul, smul_eq_mul,
    mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact ⟨rfl, rfl⟩

end QatlibQuantumEntanglement.Papers.WitSurvey14
