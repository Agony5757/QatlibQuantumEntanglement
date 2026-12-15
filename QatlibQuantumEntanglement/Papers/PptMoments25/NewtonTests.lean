module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith

/-!
# Elementary symmetric tests and the Newton moment recurrence

arXiv:2503.17525v1, Lemma 3 and Eq. (14). Vieta's formula gives
positivity of the characteristic polynomial with reflected argument
if the elementary symmetric tests are nonnegative. Newton's
recurrence expresses these tests using traces of powers.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptMoments25

open Matrix Polynomial Unitary
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The multiset of real eigenvalues used in the elementary symmetric
tests, including multiplicities. -/
noncomputable def spectrumList {H : Matrix I I ℂ} (hH : H.IsHermitian) : Multiset ℝ :=
  (Finset.univ : Finset I).val.map hH.eigenvalues

/-- Lemma 3. Nonnegativity of every elementary symmetric test is
equivalent to positive semidefiniteness of a finite Hermitian matrix. -/
theorem posSemidef_iff_esymm_nonneg {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ k, 0 ≤ (spectrumList hH).esymm k := by
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h k
    rw [spectrumList, Finset.esymm_map_val]
    exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => h i
  · intro h i
    change 0 ≤ hH.eigenvalues i
    by_contra! hi
    let x := -hH.eigenvalues i
    let s := spectrumList hH
    have hx : 0 < x := neg_pos.mpr hi
    have hroot : x + hH.eigenvalues i = 0 := neg_add_cancel _
    have hmem : 0 ∈ s.map (fun r => x + r) := by
      rw [Multiset.mem_map]
      exact ⟨hH.eigenvalues i, Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, hroot⟩
    have hzero := Multiset.prod_eq_zero hmem
    have heval := congrArg (Polynomial.eval x) (Multiset.prod_X_add_C_eq_sum_esymm s)
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow] at heval
    have hterm (j : ℕ) : 0 ≤ s.esymm j * x ^ (s.card - j) :=
      mul_nonneg (h j) (pow_nonneg hx.le _)
    have hconst : 0 < s.esymm 0 * x ^ (s.card - 0) := by
      simpa using pow_pos hx s.card
    have hsum : 0 < ∑ j ∈ Finset.range (s.card + 1), (s.esymm j * x ^ (s.card - j)) :=
      hconst.trans_le (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    exact hsum.ne' (heval.symm.trans hzero)

/-- The trace of each power is the corresponding spectral moment. -/
theorem trace_pow_re_eq_power_sum {H : Matrix I I ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (H ^ k).trace.re = ∑ i, hH.eigenvalues i ^ k := by
  let U := hH.eigenvectorUnitary
  let M := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hM : H = conjStarAlgAut ℂ _ U M := hH.spectral_theorem
  have hk : H ^ k = conjStarAlgAut ℂ _ U (M ^ k) := by
    rw [map_pow, ← hM]
  rw [hk, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  change (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) ^ k).trace.re = _
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [← Complex.ofReal_pow]

/-- Newton's identity in Eq. (14), with the power sums given by matrix
trace moments. The sign is written in antidiagonal form. -/
theorem newton_trace_recurrence {H : Matrix I I ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (k : ℝ) * (spectrumList hH).esymm k =
      (-1 : ℝ) ^ (k + 1) *
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : ℝ) ^ a.1 * (spectrumList hH).esymm a.1 * (H ^ a.2).trace.re := by
  have h := congrArg (MvPolynomial.aeval hH.eigenvalues) (MvPolynomial.mul_esymm_eq_sum I ℝ k)
  simp_rw [trace_pow_re_eq_power_sum hH]
  simpa [map_mul, map_pow, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm, spectrumList,
    MvPolynomial.psum] using h

/-- Partial transposition of one subsystem preserves Hermiticity. -/
theorem partialTranspose_isHermitian {A B : Type*}
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsHermitian) :
    (partialTransposeRef ρ).IsHermitian := by
  ext p q
  exact congrFun (congrFun hρ (q.1, p.2)) (p.1, q.2)

/-- The full set of finite elementary symmetric tests characterizes
PPT for Hermitian bipartite inputs. -/
theorem ppt_iff_esymm_nonneg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.IsHermitian) :
    (partialTransposeRef ρ).PosSemidef ↔
      ∀ k, 0 ≤ (spectrumList (partialTranspose_isHermitian hρ)).esymm k :=
  posSemidef_iff_esymm_nonneg (partialTranspose_isHermitian hρ)

end QatlibQuantumEntanglement.Papers.PptMoments25
