module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import QatlibQuantumEntanglement.Papers.BellAssump24.FactorizedCorrelators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cartesian spin-one generators and the spectral projection identities

Hanotel and Loubenets, arXiv:2503.05172v2, the local spin-one model and Eq. (2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpinOneChsh25

open Matrix
open scoped ComplexOrder

private def core (z u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![z,u,0;v,0,u;0,v,-z]

private noncomputable def transverse (x y : ℝ) : ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ))

/-- The Cartesian direction observable of spin one in the z basis. -/
noncomputable def observable (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let u : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ))
  !![(z : ℂ),u,0;star u,0,u;0,star u,-(z : ℂ)]

private theorem observable_core (x y z : ℝ) :
    observable x y z = core z (transverse x y) (star (transverse x y)) := rfl

/-- The direction observable is Hermitian for every real direction. -/
theorem observable_hermitian (x y z : ℝ) : (observable x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [observable_core,core,Matrix.conjTranspose_apply]

private theorem core_cube (z u v : ℂ) :
    core z u v * core z u v * core z u v = (z*z + 2*u*v) • core z u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;> ring

private theorem transverse_normSq (x y : ℝ) :
    Complex.normSq (transverse x y) = (x ^ 2 + y ^ 2) / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : Complex.normSq ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1/2 := by
    rw [Complex.normSq_ofReal]
    nlinarith
  have h₂ : Complex.normSq ((x : ℂ) - Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]
  rw [transverse, Complex.normSq_mul, h₁, h₂]
  ring

/-- The cubic relation encodes the normalized spin spectrum. -/
theorem observable_cube (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    observable x y z * observable x y z * observable x y z = observable x y z := by
  rw [observable_core, core_cube]
  have hc : ((z : ℂ) * z + 2 * transverse x y * star (transverse x y)) = 1 := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, transverse_normSq]
    exact_mod_cast (show z*z + 2 * ((x^2+y^2)/2) = 1 by nlinarith)
  rw [hc, one_smul]

private theorem one_sub_pos (S : Matrix (Fin 3) (Fin 3) ℂ) (hS : S.IsHermitian)
    (hC : S*S*S=S) : (1-S).PosSemidef := by
  let Z := 1 - S*S
  let M := S*S - S
  have hZ : Zᴴ = Z := by simp [Z, Matrix.conjTranspose_mul, hS.eq]
  have hM : Mᴴ = M := by simp [M, Matrix.conjTranspose_mul, hS.eq]
  have h₃ : S*(S*S)=S := by rw [← mul_assoc, hC]
  have h₄ : S*(S*(S*S))=S*S := by rw [h₃]
  have he : (1-S)+(1-S) = Zᴴ * Z + Zᴴ * Z + Mᴴ * M := by
    rw [hZ,hM]
    dsimp [Z,M]
    noncomm_ring [h₃,h₄]
  have hhalf : 0 ≤ (1/2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hp := ((Matrix.posSemidef_conjTranspose_mul_self Z).add
    (Matrix.posSemidef_conjTranspose_mul_self Z)).add (Matrix.posSemidef_conjTranspose_mul_self M)
  have hp' := hp.smul hhalf
  rw [← he, ← two_smul ℂ, smul_smul, show (1/2 : ℂ)*2=1 by norm_num, one_smul] at hp'
  exact hp'

/-- A spin-one observable on a unit direction has expectation in
the signed unit interval for every positive trace-one spin state. -/
theorem expectation_abs_le (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.PosSemidef)
    (htrace : ρ.trace = 1) (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    |(ρ * observable x y z).trace.re| ≤ 1 := by
  let S := observable x y z
  have hS : S.IsHermitian := observable_hermitian x y z
  have hC : S*S*S=S := observable_cube x y z h
  have hneg : (-S)*(-S)*(-S)= -S := by simp [hC]
  have h₁ := (Complex.nonneg_iff.mp
    (QatlibQuantumEntanglement.Concepts.Separability.PptPairing.trace_mul_posSemidef_nonneg
      hρ (one_sub_pos S hS hC))).1
  have h₂ := (Complex.nonneg_iff.mp
    (QatlibQuantumEntanglement.Concepts.Separability.PptPairing.trace_mul_posSemidef_nonneg
      hρ (one_sub_pos (-S) hS.neg hneg))).1
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_neg, Matrix.trace_neg,
    htrace, Complex.sub_re, Complex.one_re, Complex.neg_re] at h₁ h₂
  change |(ρ*S).trace.re| ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- The spin-one CHSH value in a finite product-state mixture respects
the separable upper bound of two. -/
theorem mixture_chsh_le {H : Type*} [Fintype H] (w : H → ℝ)
    (ρA ρB : H → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ t, (ρA t).PosSemidef) (hB : ∀ t, (ρB t).PosSemidef)
    (htA : ∀ t, (ρA t).trace = 1) (htB : ∀ t, (ρB t).trace = 1)
    (u v : Bool → Fin 3 → ℝ)
    (hu : ∀ b, (u b 0)^2+(u b 1)^2+(u b 2)^2=1)
    (hv : ∀ b, (v b 0)^2+(v b 1)^2+(v b 2)^2=1)
    (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = 1) :
    let A := fun t b => (ρA t * observable (u b 0) (u b 1) (u b 2)).trace.re
    let B := fun t b => (ρB t * observable (v b 0) (v b 1) (v b 2)).trace.re
    |BellAssump24.value (BellAssump24.correlation w A B)| ≤ 2 := by
  dsimp only
  exact BellAssump24.factorized_abs_le w _ _ hw ht
    (fun t b => expectation_abs_le _ (hA t) (htA t) _ _ _ (hu b))
    (fun t b => expectation_abs_le _ (hB t) (htB t) _ _ _ (hv b))

end QatlibQuantumEntanglement.Papers.SpinOneChsh25
