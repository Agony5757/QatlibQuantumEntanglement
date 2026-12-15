module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Mathlib.Tactic.Linarith

/-!
# Inclusion of detection sets for finer entangled states

Wang, arXiv:1605.04073v1, Appendix A, Lemmas A1 and A2. A detector
is Hermitian and nonnegative on the separable cone. On a density
operator it is an entanglement witness whenever its expectation is negative.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SuperWitness16

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Real trace expectation used for the detection set. -/
noncomputable def expectation (W ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  (W * ρ).trace.re

/-- Hermitian operators nonnegative on all separable operators. -/
def Admissible (W : Matrix (A × B) (A × B) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ S, IsSeparable S → 0 ≤ expectation W S

/-- An operator is finer if each witness of the second operator also
detects the first. -/
def Finer (ρ₂ ρ₁ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ W, Admissible W → expectation W ρ₁ < 0 → expectation W ρ₂ < 0

private theorem expectation_add_left (W V ρ : Matrix (A × B) (A × B) ℂ) :
    expectation (W + V) ρ = expectation W ρ + expectation V ρ := by
  simp [expectation, add_mul, Matrix.trace_add, Complex.add_re]

private theorem expectation_smul_left (t : ℝ) (W ρ : Matrix (A × B) (A × B) ℂ) :
    expectation ((t : ℂ) • W) ρ = t * expectation W ρ := by
  simp [expectation, Matrix.smul_mul, Matrix.trace_smul, Complex.mul_re]

private theorem expectation_add_right (W ρ σ : Matrix (A × B) (A × B) ℂ) :
    expectation W (ρ + σ) = expectation W ρ + expectation W σ := by
  simp [expectation, mul_add, Matrix.trace_add, Complex.add_re]

private theorem expectation_smul_right (t : ℝ) (W ρ : Matrix (A × B) (A × B) ℂ) :
    expectation W ((t : ℂ) • ρ) = t * expectation W ρ := by
  simp [expectation, Matrix.mul_smul, Matrix.trace_smul, Complex.mul_re]

/-- The separable-remainder implication of Lemma A2. Mixing with a
separable operator removes no witnesses from the original finer operator. -/
theorem finer_than_separable_mixture {ρ σ : Matrix (A × B) (A × B) ℂ}
    (hσ : IsSeparable σ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1) :
    Finer ρ (((1 - ε : ℝ) : ℂ) • ρ + (ε : ℂ) • σ) := by
  intro W hW hneg
  rw [expectation_add_right, expectation_smul_right, expectation_smul_right] at hneg
  by_contra! hρ
  exact (not_lt_of_ge (add_nonneg (mul_nonneg (sub_nonneg.mpr hε₁.le) hρ)
    (mul_nonneg hε (hW.2 σ hσ)))) hneg

private theorem admissible_add_smul {W V : Matrix (A × B) (A × B) ℂ}
    (hW : Admissible W) (hV : Admissible V) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (W + (t : ℂ) • V) := by
  refine ⟨hW.1.add (hV.1.smul (by simp [IsSelfAdjoint])), ?_⟩
  intro S hS
  rw [expectation_add_left, expectation_smul_left]
  exact add_nonneg (hW.2 S hS) (mul_nonneg ht (hV.2 S hS))

/-- Lemma A1(i). At an admissible supporting operator with zero expectation
on a detected state, any finer state's expectation is nonpositive. -/
theorem expectation_nonpos_of_finer {ρ₁ ρ₂ W : Matrix (A × B) (A × B) ℂ}
    (hfin : Finer ρ₂ ρ₁) (hW : Admissible W) (hzero : expectation W ρ₁ = 0)
    (hdet : ∃ V, Admissible V ∧ expectation V ρ₁ < 0) : expectation W ρ₂ ≤ 0 := by
  obtain ⟨V, hV, hn⟩ := hdet
  by_contra! hp
  let t := -(expectation V ρ₂) / expectation W ρ₂
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (hfin V hV hn).le) hp.le
  have h := hfin (V + (t : ℂ) • W) (admissible_add_smul hV hW ht) (by
    simpa only [expectation_add_left, expectation_smul_left, hzero, mul_zero, add_zero] using hn)
  rw [expectation_add_left, expectation_smul_left, show t * expectation W ρ₂ =
    -expectation V ρ₂ by exact div_mul_cancel₀ _ (ne_of_gt hp), add_neg_cancel] at h
  exact (lt_irrefl 0) h

/-- Lemma A1(ii), using trace-one normalization of both states. -/
theorem expectation_le_of_finer_of_neg [DecidableEq A] [DecidableEq B]
    {ρ₁ ρ₂ W : Matrix (A × B) (A × B) ℂ} (hfin : Finer ρ₂ ρ₁) (hW : Admissible W)
    (hn : expectation W ρ₁ < 0) (ht₁ : ρ₁.trace = 1) (ht₂ : ρ₂.trace = 1) :
    expectation W ρ₂ ≤ expectation W ρ₁ := by
  have hI : Admissible (1 : Matrix (A × B) (A × B) ℂ) := by
    refine ⟨Matrix.PosSemidef.one.isHermitian, ?_⟩
    intro S hS
    simpa only [expectation, one_mul, Complex.zero_re] using
      ((Complex.le_def.mp hS.posSemidef.trace_nonneg).1)
  have hone (ρ : Matrix (A × B) (A × B) ℂ) (ht : ρ.trace = 1) :
      expectation (1 : Matrix (A × B) (A × B) ℂ) ρ = 1 := by
    simp [expectation, ht]
  have hz :
      expectation (W + ((-expectation W ρ₁ : ℝ) : ℂ) • 1) ρ₁ = 0 := by
    rw [expectation_add_left, expectation_smul_left, hone _ ht₁, mul_one, add_neg_cancel]
  have h := expectation_nonpos_of_finer hfin
    (admissible_add_smul hW hI (neg_nonneg.mpr hn.le)) hz ⟨W, hW, hn⟩
  rw [expectation_add_left, expectation_smul_left, hone _ ht₂, mul_one] at h
  exact sub_nonpos.mp (by rwa [sub_eq_add_neg])

end QatlibQuantumEntanglement.Papers.SuperWitness16
