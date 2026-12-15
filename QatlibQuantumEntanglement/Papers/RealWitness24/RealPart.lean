module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Separable
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum

/-!
# Real parts of bipartite entanglement witnesses

The real-part operation and trace identities from Shen, Chen and Bian,
arXiv:2408.08574v2, §III, Theorem 8 and Lemma 5(ii).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RealWitness24

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {n A B : Type*}

open ComplexConjugate in
/-- Entrywise complex conjugation in the fixed matrix basis. -/
def entrywiseConj (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X.map conj

open ComplexConjugate in
private theorem entrywiseConj_eq_transpose {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    entrywiseConj X = X.transpose := by
  ext i j
  have h := congrArg (fun Y : Matrix n n ℂ => Y j i) hX.eq
  simpa [entrywiseConj] using h

/-- On Hermitian matrices, the real part is the average with the ordinary transpose. -/
noncomputable def realPart (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (2⁻¹ : ℂ) • (X + entrywiseConj X)

/-- The average has real entries. -/
theorem entrywiseConj_realPart (X : Matrix n n ℂ) :
    entrywiseConj (realPart X) = realPart X := by
  ext i j
  simp [entrywiseConj, realPart, map_ofNat, add_comm, mul_add]

/-- The real part stays Hermitian. -/
theorem realPart_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (realPart X).IsHermitian := by
  rw [realPart, entrywiseConj_eq_transpose hX]
  exact (hX.add hX.transpose).smul (by simp [IsSelfAdjoint])

/-- The real part of a positive matrix is positive. -/
theorem realPart_posSemidef {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (realPart X).PosSemidef := by
  rw [realPart, entrywiseConj_eq_transpose hX.isHermitian]
  exact (hX.add hX.transpose).smul (by norm_num [Complex.le_def])

/-- Averaging with entrywise conjugation preserves normalization. -/
theorem trace_realPart_eq_one [Fintype n] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (htrace : X.trace = 1) : (realPart X).trace = 1 := by
  rw [realPart, entrywiseConj_eq_transpose hX, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_transpose, htrace]
  norm_num

private theorem separable_transpose {X : Matrix (A × B) (A × B) ℂ} (hX : IsSeparable X) :
    IsSeparable X.transpose := by
  obtain ⟨k, P, Q, hP, hQ, rfl⟩ := hX
  have h :
      (∑ i, P i ⊗ₖ Q i).transpose = ∑ i, (P i).transpose ⊗ₖ (Q i).transpose := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact isSeparable_sum_kronecker _ _ (fun i => (hP i).transpose) (fun i => (hQ i).transpose)

/-- Entrywise conjugation preserves the separable cone. -/
theorem separable_entrywiseConj [Finite A] [Finite B] {X : Matrix (A × B) (A × B) ℂ}
    (hX : IsSeparable X) : IsSeparable (entrywiseConj X) := by
  rw [entrywiseConj_eq_transpose hX.posSemidef.isHermitian]
  exact separable_transpose hX

variable [Fintype A] [Fintype B]

/-- A Hermitian matrix detects a state if it pairs nonnegatively with all separable
operators and pairs strictly negatively with the state. -/
def Detects (W X : Matrix (A × B) (A × B) ℂ) : Prop :=
  W.IsHermitian ∧ (∀ S, IsSeparable S → 0 ≤ (W * S).trace.re) ∧ (W * X).trace.re < 0

private theorem trace_mul_entrywiseConj [Fintype n] {W X : Matrix n n ℂ}
    (hW : W.IsHermitian) (hX : X.IsHermitian) :
    (entrywiseConj W * entrywiseConj X).trace = (W * X).trace := by
  rw [entrywiseConj_eq_transpose hW, entrywiseConj_eq_transpose hX, Matrix.trace_transpose_mul]

/-- Conjugating both the witness and the state preserves detection, as in Lemma 5(ii). -/
theorem detects_entrywiseConj {W X : Matrix (A × B) (A × B) ℂ} (hX : X.IsHermitian)
    (h : Detects W X) : Detects (entrywiseConj W) (entrywiseConj X) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [entrywiseConj_eq_transpose h.1]
    exact h.1.transpose
  · intro S hS
    have hSt := h.2.1 _ (separable_entrywiseConj hS)
    rw [entrywiseConj_eq_transpose hS.posSemidef.isHermitian] at hSt
    rw [entrywiseConj_eq_transpose h.1]
    have htrace := Matrix.trace_transpose_mul W Sᵀ
    rw [Matrix.transpose_transpose] at htrace
    rwa [htrace]
  · rw [trace_mul_entrywiseConj h.1 hX]
    exact h.2.2

/-- Equations (7)–(8): a real Hermitian witness has the same expectation on the
state, its entrywise conjugate, and its real part. -/
theorem real_witness_expectation {W X : Matrix (A × B) (A × B) ℂ}
    (hW : W.IsHermitian) (hreal : entrywiseConj W = W) (hX : X.IsHermitian) :
    (W * entrywiseConj X).trace = (W * X).trace ∧ (W * realPart X).trace = (W * X).trace := by
  have h := trace_mul_entrywiseConj hW hX
  rw [hreal] at h
  refine ⟨h, ?_⟩
  rw [realPart, Matrix.mul_smul, mul_add, Matrix.trace_smul, Matrix.trace_add, h]
  ring

/-- Theorem 8(i): a real witness detects the conjugate and real part of any
Hermitian input it detects. -/
theorem real_witness_detects_realPart {W X : Matrix (A × B) (A × B) ℂ}
    (hreal : entrywiseConj W = W) (hX : X.IsHermitian) (h : Detects W X) :
    Detects W (entrywiseConj X) ∧ Detects W (realPart X) := by
  obtain ⟨hc, hr⟩ := real_witness_expectation h.1 hreal hX
  exact ⟨⟨h.1, h.2.1, hc ▸ h.2.2⟩, ⟨h.1, h.2.1, hr ▸ h.2.2⟩⟩

/-- Theorem 8(i): if the state is real, the conjugate and the real part of
any detecting witness also detect it. -/
theorem real_state_detected_by_realPart {W X : Matrix (A × B) (A × B) ℂ}
    (hreal : entrywiseConj X = X) (hX : X.IsHermitian) (h : Detects W X) :
    Detects (entrywiseConj W) X ∧ Detects (realPart W) X := by
  have hc := detects_entrywiseConj hX h
  rw [hreal] at hc
  have expectation (S : Matrix (A × B) (A × B) ℂ) :
      ((realPart W) * S).trace.re = ((W * S).trace.re + (entrywiseConj W * S).trace.re) / 2 := by
    rw [realPart, Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp [Complex.mul_re, div_eq_mul_inv, mul_add, mul_comm]
  refine ⟨hc, realPart_isHermitian h.1, ?_, ?_⟩
  · intro S hS
    rw [expectation]
    exact div_nonneg (add_nonneg (h.2.1 S hS) (hc.2.1 S hS)) (by norm_num)
  · rw [expectation]
    exact div_neg_of_neg_of_pos (add_neg h.2.2 hc.2.2) (by norm_num)

/-- Real-witness detection is equivalent to ordinary witness detection
of the real part, before using existence of separating witnesses. -/
theorem exists_real_witness_iff_detectable_realPart (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.IsHermitian) :
    (∃ W, entrywiseConj W = W ∧ Detects W X) ↔ ∃ V, Detects V (realPart X) := by
  constructor
  · rintro ⟨W, hW, hdet⟩
    exact ⟨W, (real_witness_detects_realPart hW hX hdet).2⟩
  · rintro ⟨V, hdet⟩
    have h := (real_state_detected_by_realPart (entrywiseConj_realPart X)
      (realPart_isHermitian hX) hdet).2
    have hreal := entrywiseConj_realPart V
    have htrace := (real_witness_expectation h.1 hreal hX).2
    exact ⟨realPart V, hreal, h.1, h.2.1, htrace ▸ h.2.2⟩

/-- The necessity in Theorem 8(ii): real-witness detection certifies that
the real part of the input is outside the separable cone. -/
theorem not_separable_realPart_of_real_witness {W X : Matrix (A × B) (A × B) ℂ}
    (hreal : entrywiseConj W = W) (hX : X.IsHermitian) (h : Detects W X) :
    ¬ IsSeparable (realPart X) := by
  intro hS
  have hdet := (real_witness_detects_realPart hreal hX h).2
  exact (not_lt_of_ge (hdet.2.1 _ hS)) hdet.2.2

end QatlibQuantumEntanglement.Papers.RealWitness24
