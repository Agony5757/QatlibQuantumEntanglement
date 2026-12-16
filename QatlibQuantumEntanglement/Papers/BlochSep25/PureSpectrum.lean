module

public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.Entanglement

/-!
# Pure two-qubit spectra in Azuma and Ban

Equations (6)–(8) of [AzumaBan2009] relate the spectra of the reduced density
matrix and the partially transposed projector to the pure-state concurrence.
Equations (49), (53), and (55) relate the determinant for a two-projector
mixture to the same concurrence.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BlochSep25

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexConjugate ComplexOrder

/-- Pure two-qubit concurrence in the computational basis, Eq. (7). -/
noncomputable def pureConcurrence (ψ : QState (Fin 2 × Fin 2)) : ℝ :=
  2 * ‖(bipartiteMatrix ψ).det‖

/-- The concurrence of a normalized pure two-qubit state is at most one. -/
theorem pureConcurrence_le_one (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) :
    pureConcurrence ψ ≤ 1 := by
  have hsum : ‖ψ (0, 0)‖ ^ 2 + ‖ψ (0, 1)‖ ^ 2 +
      (‖ψ (1, 0)‖ ^ 2 + ‖ψ (1, 1)‖ ^ 2) = 1 := by
    simpa only [Normalized, Fintype.sum_prod_type, Fin.sum_univ_two] using hψ
  have hnorm := norm_sub_le (ψ (0, 0) * ψ (1, 1)) (ψ (0, 1) * ψ (1, 0))
  rw [norm_mul, norm_mul] at hnorm
  rw [pureConcurrence, Matrix.det_fin_two]
  change 2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖ ≤ 1
  nlinarith only [hsum, hnorm, sq_nonneg (‖ψ (0, 0)‖ - ‖ψ (1, 1)‖),
    sq_nonneg (‖ψ (0, 1)‖ - ‖ψ (1, 0)‖)]

private theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (!![M 1 1, M 1 2, M 1 3; M 2 1, M 2 2, M 2 3; M 3 1, M 3 2, M 3 3]).det -
      M 0 1 * (!![M 1 0, M 1 2, M 1 3; M 2 0, M 2 2, M 2 3; M 3 0, M 3 2, M 3 3]).det +
      M 0 2 * (!![M 1 0, M 1 1, M 1 3; M 2 0, M 2 1, M 2 3; M 3 0, M 3 1, M 3 3]).det -
      M 0 3 * (!![M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2; M 3 0, M 3 1, M 3 2]).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have minor0 : M.submatrix Fin.succ (0 : Fin 4).succAbove =
      !![M 1 1, M 1 2, M 1 3; M 2 1, M 2 2, M 2 3; M 3 1, M 3 2, M 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor1 : M.submatrix Fin.succ (1 : Fin 4).succAbove =
      !![M 1 0, M 1 2, M 1 3; M 2 0, M 2 2, M 2 3; M 3 0, M 3 2, M 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor2 : M.submatrix Fin.succ (2 : Fin 4).succAbove =
      !![M 1 0, M 1 1, M 1 3; M 2 0, M 2 1, M 2 3; M 3 0, M 3 1, M 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minor3 : M.submatrix Fin.succ (3 : Fin 4).succAbove =
      !![M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2; M 3 0, M 3 1, M 3 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [minor0, minor1, minor2, minor3]
  norm_num
  ring

private theorem partialTranspose_det_shift (ψ : QState (Fin 2 × Fin 2)) (x : ℂ) :
    let k := (bipartiteMatrix ψ).det * conj ((bipartiteMatrix ψ).det)
    let w := ∑ i, ψ i * conj (ψ i)
    (x • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      PartialTranspose (outerProduct ψ)).det = (x ^ 2 - k) * (x ^ 2 - w * x + k) := by
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let a := ψ (0, 0)
  let b := ψ (0, 1)
  let c := ψ (1, 0)
  let d := ψ (1, 1)
  have hmatrix :
      (x • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        PartialTranspose (outerProduct ψ)).submatrix e e =
      !![x - a * conj a, -b * conj a, -a * conj c, -b * conj c;
         -a * conj b, x - b * conj b, -a * conj d, -b * conj d;
         -c * conj a, -d * conj a, x - c * conj c, -d * conj c;
         -c * conj b, -d * conj b, -c * conj d, x - d * conj d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, a, b, c, d, finProdFinEquiv, partialTranspose_apply, outerProduct_apply,
        Fin.divNat, Fin.modNat]
  rw [← Matrix.det_submatrix_equiv_self e, hmatrix]
  simp [det_fin_four, Matrix.det_fin_three, Matrix.det_fin_two, bipartiteMatrix,
    Fintype.sum_prod_type, Fin.sum_univ_two, a, b, c, d]
  ring

private theorem concurrence_half_sq (ψ : QState (Fin 2 × Fin 2)) :
    (bipartiteMatrix ψ).det * conj ((bipartiteMatrix ψ).det) =
      ((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  simp [pureConcurrence]

/-- The first marginal of a normalized pure two-qubit state has a quadratic
characteristic polynomial with trace one and determinant `(C / 2) ^ 2`, as in Eq. (6). -/
theorem reduced_det_shift_concurrence
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) (x : ℂ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - PartialTrace (outerProduct ψ)).det =
      x ^ 2 - x + ((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 2 := by
  let M := PartialTrace (outerProduct ψ)
  have hgram : M = bipartiteMatrix ψ * (bipartiteMatrix ψ).conjTranspose := by
    ext1 i j
    simp only [M, PartialTrace, outerProduct_apply, Matrix.mul_apply, bipartiteMatrix,
      Matrix.of_apply, Matrix.conjTranspose_apply, starRingEnd_apply]
  have htrace : M.trace = 1 := by
    exact (trace_partialTrace _).trans (outerProduct_density hψ).2
  have hdet : M.det = ((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose]
    exact concurrence_half_sq ψ
  calc
    (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = x ^ 2 - M.trace * x + M.det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
      ring
    _ = _ := by rw [htrace, one_mul, hdet]

/-- Factorization of the characteristic polynomial evaluated at `x` for the
partial transpose of a normalized pure two-qubit state. The first factor gives
the eigenvalues `± C / 2` and the second the reduced-state eigenvalues in Eq. (8). -/
theorem partialTranspose_det_shift_concurrence
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) (x : ℂ) :
    (x • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      PartialTranspose (outerProduct ψ)).det =
      (x ^ 2 - ((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 2) *
        (x ^ 2 - x + ((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 2) := by
  have hw : (∑ i, ψ i * conj (ψ i)) = (1 : ℂ) := by
    exact (outerProduct_density hψ).2
  simpa only [hw, concurrence_half_sq, one_mul] using partialTranspose_det_shift ψ x

private theorem reduced_quadratic_roots
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) (x : ℂ) :
    let C := pureConcurrence ψ
    let d := Real.sqrt (1 - C ^ 2)
    (x - (((1 + d) / 2 : ℝ) : ℂ)) * (x - (((1 - d) / 2 : ℝ) : ℂ)) =
      x ^ 2 - x + ((C / 2 : ℝ) : ℂ) ^ 2 := by
  dsimp only
  let C := pureConcurrence ψ
  let d := Real.sqrt (1 - C ^ 2)
  have hC₀ : 0 ≤ C := by unfold C pureConcurrence; positivity
  have hd : d ^ 2 = 1 - C ^ 2 := by
    exact Real.sq_sqrt (by nlinarith only [hC₀, pureConcurrence_le_one ψ hψ, sq_nonneg (1 - C)])
  have hsum : (((1 + d) / 2 : ℝ) : ℂ) + (((1 - d) / 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show (1 + d) / 2 + (1 - d) / 2 = (1 : ℝ) by ring)
  have hprod : (((1 + d) / 2 : ℝ) : ℂ) * (((1 - d) / 2 : ℝ) : ℂ) =
      ((C / 2 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (show (1 + d) / 2 * ((1 - d) / 2) = (C / 2) ^ 2 by
      nlinarith only [hd])
  calc
    _ = x ^ 2 - ((((1 + d) / 2 : ℝ) : ℂ) + (((1 - d) / 2 : ℝ) : ℂ)) * x +
        ((((1 + d) / 2 : ℝ) : ℂ) * (((1 - d) / 2 : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hsum, one_mul, hprod]

/-- The characteristic polynomial of the first marginal splits at the two
roots of Eq. (6), with multiplicities. -/
theorem reduced_det_shift_roots
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) (x : ℂ) :
    let d := Real.sqrt (1 - pureConcurrence ψ ^ 2)
    (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - PartialTrace (outerProduct ψ)).det =
      (x - (((1 + d) / 2 : ℝ) : ℂ)) * (x - (((1 - d) / 2 : ℝ) : ℂ)) :=
  (reduced_det_shift_concurrence ψ hψ x).trans (reduced_quadratic_roots ψ hψ x).symm

/-- The characteristic polynomial of the partially transposed projector
splits at the four roots of Eq. (8), with multiplicities. -/
theorem partialTranspose_det_shift_roots
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) (x : ℂ) :
    let C := pureConcurrence ψ
    let d := Real.sqrt (1 - C ^ 2)
    (x • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      PartialTranspose (outerProduct ψ)).det =
      (x - ((C / 2 : ℝ) : ℂ)) * (x + ((C / 2 : ℝ) : ℂ)) *
        ((x - (((1 + d) / 2 : ℝ) : ℂ)) * (x - (((1 - d) / 2 : ℝ) : ℂ))) := by
  dsimp only
  rw [partialTranspose_det_shift_concurrence ψ hψ, reduced_quadratic_roots ψ hψ]
  ring

/-- In the pure two-qubit case the determinant of the partial transpose is
minus the fourth power of half the concurrence, by Eq. (8). -/
theorem partialTranspose_det_eq_neg_concurrence_pow
    (ψ : QState (Fin 2 × Fin 2)) (hψ : Normalized ψ) :
    (PartialTranspose (outerProduct ψ)).det = -((pureConcurrence ψ / 2 : ℝ) : ℂ) ^ 4 := by
  simpa [Matrix.det_neg, pow_succ, mul_assoc] using
    partialTranspose_det_shift_concurrence ψ hψ 0

/-- The mixture from Eq. (49) after the product ket has been rotated to
the computational basis vector `|00⟩`. -/
noncomputable def zeroKetMixture (p : ℝ) (ψ : QState (Fin 2 × Fin 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (p : ℂ) • outerProduct (Ket (0, 0)) + (((1 - p : ℝ) : ℂ)) • outerProduct ψ

/-- The determinant of the partial transpose of the mixture in Eq. (49)
equals `-Y/16` for the discriminant expression `Y` in Eq. (53). This
polynomial identity also holds at the two endpoints of the mixture. -/
theorem partialTranspose_zeroKetMixture_det (p : ℝ) (ψ : QState (Fin 2 × Fin 2)) :
    let C := pureConcurrence ψ
    let Y := (1 - p) ^ 3 * C ^ 2 * ((1 - p) * C ^ 2 + 4 * p * ‖ψ (1, 1)‖ ^ 2)
    (PartialTranspose (zeroKetMixture p ψ)).det = ((-Y / 16 : ℝ) : ℂ) := by
  dsimp only
  let e : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  let a := ψ (0, 0)
  let b := ψ (0, 1)
  let c := ψ (1, 0)
  let d := ψ (1, 1)
  let w : ℂ := 1 - (p : ℂ)
  have hmatrix : (PartialTranspose (zeroKetMixture p ψ)).submatrix e e =
      !![(p : ℂ) + w * (a * conj a), w * (b * conj a), w * (a * conj c), w * (b * conj c);
        w * (a * conj b), w * (b * conj b), w * (a * conj d), w * (b * conj d);
        w * (c * conj a), w * (d * conj a), w * (c * conj c), w * (d * conj c);
        w * (c * conj b), w * (d * conj b), w * (c * conj d), w * (d * conj d)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, a, b, c, d, w, zeroKetMixture, finProdFinEquiv, partialTranspose_apply,
        outerProduct_apply, ket_apply, Fin.divNat, Fin.modNat]
  have hk : ((pureConcurrence ψ : ℝ) : ℂ) ^ 2 =
      4 * ((bipartiteMatrix ψ).det * conj ((bipartiteMatrix ψ).det)) := by
    rw [concurrence_half_sq, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hd : ((‖ψ (1, 1)‖ : ℝ) : ℂ) ^ 2 = d * conj d := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [← Matrix.det_submatrix_equiv_self e, hmatrix]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, hk, hd]
  simp [det_fin_four, Matrix.det_fin_three, Matrix.det_fin_two, bipartiteMatrix,
    w, a, b, c, d]
  ring

/-- Every Eq. (49) mixture with positive pure-state concurrence and
nonzero pure-state weight is entangled, including the pure endpoint. -/
theorem zeroKetMixture_not_separable (p : ℝ) (ψ : QState (Fin 2 × Fin 2))
    (hp : 0 ≤ p) (hp1 : p < 1) (hC : 0 < pureConcurrence ψ) :
    ¬ IsSeparableState (zeroKetMixture p ψ) := by
  intro hsep
  have hdet := (partialTranspose_posSemidef_of_isSeparableState _ hsep).det_nonneg
  have hweight : 0 < 1 - p := sub_pos.mpr hp1
  have hY : 0 < (1 - p) ^ 3 * pureConcurrence ψ ^ 2 *
      ((1 - p) * pureConcurrence ψ ^ 2 + 4 * p * ‖ψ (1, 1)‖ ^ 2) :=
    mul_pos (mul_pos (pow_pos hweight _) (pow_pos hC _))
      (add_pos_of_pos_of_nonneg (mul_pos hweight (pow_pos hC _))
        (mul_nonneg (mul_nonneg (by norm_num) hp) (sq_nonneg _)))
  rw [partialTranspose_zeroKetMixture_det, Complex.zero_le_real] at hdet
  linarith

end QatlibQuantumEntanglement.Papers.BlochSep25
