module

public import QuantumInfo.States.Mixed.MState
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local Bloch coefficient bound

Lemma 1 of [LiEtAl2025] follows by applying Bessel's inequality to
the normalized adjoints of the traceless operators and using the
purity bound for a trace-one positive semidefinite operator.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoQubitPpt09

open Matrix
open scoped ComplexOrder InnerProductSpace

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq ι]

private def flatten (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

omit [Fintype X] [DecidableEq ι] in
private theorem inner_flatten (A B : Matrix ι ι ℂ) :
    ⟪flatten A, flatten B⟫_ℂ = (A.conjTranspose * B).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, flatten, WithLp.ofLp_toLp,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [Fintype X] in
private theorem purity_le_one (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hTr : A.trace = 1) :
    (A * A).trace.re ≤ 1 := by
  let H : HermitianMat ι ℂ := ⟨A, hA.isHermitian.isSelfAdjoint⟩
  have hHtrace : H.trace = 1 := by
    rw [HermitianMat.trace_eq_re_trace]
    change A.trace.re = 1
    rw [hTr, Complex.one_re]
  let ρ : MState ι := ⟨H, HermitianMat.zero_le_iff.mpr hA, hHtrace⟩
  have hh : (ρ.purity : ℝ) = (A * A).trace.re := by
    rfl
  rw [← hh]
  exact ρ.purity.property.2

/-- An orthogonal traceless family of operators has the local Bloch coefficient
bound in Lemma 1, for the trace convention and normalization in Eq. (1). -/
theorem local_coefficients_bound [Nonempty ι] [DecidableEq X]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (G : X → Matrix ι ι ℂ) (k : ℝ) (hk : 0 < k)
    (hTr : ∀ i, (G i).trace = 0)
    (hOrth : ∀ i j, ((G i).conjTranspose * G j).trace =
      if i = j then (k : ℂ) else 0) :
    let d : ℝ := Fintype.card ι
    (∑ i, Complex.normSq (((d / k : ℝ) : ℂ) * (ρ * G i).trace)) ≤ (d ^ 2 - d) / k := by
  dsimp only
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Fintype.card_pos (α := ι)
  let c : ℝ := 1 / Real.sqrt k
  have hcSq : c ^ 2 = k⁻¹ := by
    unfold c
    rw [one_div, inv_pow, Real.sq_sqrt hk.le]
  have hcK : c ^ 2 * k = 1 := by rw [hcSq, inv_mul_cancel₀ hk.ne']
  let Q : Matrix ι ι ℂ := ρ - ((d⁻¹ : ℝ) : ℂ) • 1
  let f : X → EuclideanSpace ℂ (ι × ι) := fun i => flatten ((c : ℂ) • (G i).conjTranspose)
  have hstar (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪flatten ((c : ℂ) • (G i).conjTranspose),
      flatten ((c : ℂ) • (G j).conjTranspose)⟫_ℂ = _
    rw [inner_flatten, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm, hOrth]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, ← pow_two, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        hcK, Complex.ofReal_one]
    · simp [hij, Ne.symm hij]
  have hQpair (i : X) : ⟪f i, flatten Q⟫_ℂ = (c : ℂ) * (ρ * G i).trace := by
    change ⟪flatten ((c : ℂ) • (G i).conjTranspose), flatten Q⟫_ℂ = _
    rw [inner_flatten, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    unfold Q
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      hTr i, smul_zero, sub_zero, Matrix.trace_mul_comm]
  have hnormQ : ‖flatten Q‖ ^ 2 = (ρ * ρ).trace.re - d⁻¹ := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_flatten]
    have hQ : Q.conjTranspose = Q := by
      simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        hρ.isHermitian.eq, hstar, Matrix.conjTranspose_one]
    rw [hQ]
    unfold Q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, ht, Matrix.trace_one, smul_eq_mul, mul_one]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    change ((ρ * ρ).trace - ↑d⁻¹ - ↑d⁻¹ * (1 - ↑d⁻¹ * (d : ℂ))).re =
      (ρ * ρ).trace.re - d⁻¹
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hd0, sub_self, mul_zero, sub_zero,
      Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hBessel := hf.sum_inner_products_le (flatten Q) (s := Finset.univ)
  simp_rw [hQpair, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal] at hBessel
  rw [← Finset.mul_sum, ← pow_two c, hnormQ, hcSq] at hBessel
  have h := hBessel.trans (sub_le_sub_right (purity_le_one ρ hρ ht) _)
  change (∑ i, Complex.normSq (((d / k : ℝ) : ℂ) * (ρ * G i).trace)) ≤ (d ^ 2 - d) / k
  simp_rw [Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum]
  have hscaled := mul_le_mul_of_nonneg_left h (show 0 ≤ d ^ 2 / k from div_nonneg (sq_nonneg _) hk.le)
  have hcoefficient : (d / k) * (d / k) = d ^ 2 / k * k⁻¹ := by
    field_simp
  rw [hcoefficient, mul_assoc]
  have hright : d ^ 2 / k * (1 - d⁻¹) = (d ^ 2 - d) / k := by
    field_simp
  exact hscaled.trans_eq hright

end QatlibQuantumEntanglement.Papers.TwoQubitPpt09
