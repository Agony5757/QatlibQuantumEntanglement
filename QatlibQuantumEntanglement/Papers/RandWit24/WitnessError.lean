module

public import QatlibQuantumEntanglement.Papers.RandWit24.InfidelityBounds
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Bipartite tuned witness expectation

The local bounds of Eq. (17) give a finite-error lower bound for the
bipartite case of Eq. (18), including the exact quadratic correction
from the two local error budgets.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RandWit24

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem scale_le {J : Type*} {A B : Matrix J J ℂ} (h : A ≤ B)
    (c : ℝ) (hc : 0 ≤ c) : (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (Complex.zero_le_real.mpr hc)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem tensor_left_le {A B : Matrix ι ι ℂ} {C : Matrix κ κ ℂ} (h : A ≤ B)
    (hC : C.PosSemidef) : A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [Matrix.le_iff]
  have he : B ⊗ₖ C - A ⊗ₖ C = (B - A) ⊗ₖ C := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [sub_mul]
  rw [he]
  exact (Matrix.le_iff.mp h).kronecker hC

omit [DecidableEq ι] [DecidableEq κ] in
private theorem tensor_right_le {A : Matrix ι ι ℂ} {B C : Matrix κ κ ℂ} (h : B ≤ C)
    (hA : A.PosSemidef) : A ⊗ₖ B ≤ A ⊗ₖ C := by
  rw [Matrix.le_iff]
  have he : A ⊗ₖ C - A ⊗ₖ B = A ⊗ₖ (C - B) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [mul_sub]
  rw [he]
  exact hA.kronecker (Matrix.le_iff.mp h)

set_option maxHeartbeats 1000000 in
private theorem tensor_error_interval (P M : Matrix ι ι ℂ) (Q N : Matrix κ κ ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hQ₁ : Q ≤ 1) (hM : M.PosSemidef) (hM₁ : M ≤ 1)
    (hN : N.PosSemidef)
    (hL : ((1 - a : ℝ) : ℂ) • P ≤ M)
    (hR : ((1 - b : ℝ) : ℂ) • Q ≤ N)
    (hU : M ≤ ((1 - a : ℝ) : ℂ) • P + (a : ℂ) • (1 : Matrix ι ι ℂ))
    (hV : N ≤ ((1 - b : ℝ) : ℂ) • Q + (b : ℂ) • (1 : Matrix κ κ ℂ)) :
    (((1 - a) * (1 - b) : ℝ) : ℂ) • (P ⊗ₖ Q) ≤ M ⊗ₖ N ∧
      M ⊗ₖ N ≤ (((1 - a) * (1 - b) : ℝ) : ℂ) • (P ⊗ₖ Q) +
        ((a + b - a * b : ℝ) : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
  let L := ((1 - a : ℝ) : ℂ) • P
  let R := ((1 - b : ℝ) : ℂ) • Q
  have hLP : L.PosSemidef := hP.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ha₁))
  have hRP : R.PosSemidef := hQ.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hb₁))
  have he : L ⊗ₖ R = (((1 - a) * (1 - b) : ℝ) : ℂ) • (P ⊗ₖ Q) := by
    simp only [L, R, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul]
    rw [mul_comm]
  rw [← he]
  constructor
  · exact (tensor_right_le hR hLP).trans (tensor_left_le hL hN)
  · have hMone : M ⊗ₖ (1 : Matrix κ κ ℂ) ≤ 1 := by
      simpa only [one_kronecker_one] using tensor_left_le hM₁ (Matrix.PosSemidef.one (n := κ))
    have hRone : R ≤ ((1 - b : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) :=
      scale_le hQ₁ (1 - b) (sub_nonneg.mpr hb₁)
    have hRR : (1 : Matrix ι ι ℂ) ⊗ₖ R ≤
        ((1 - b : ℝ) : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
      simpa only [Matrix.kronecker_smul, one_kronecker_one] using
        tensor_right_le hRone (Matrix.PosSemidef.one (n := ι))
    calc
      M ⊗ₖ N ≤ M ⊗ₖ (R + (b : ℂ) • (1 : Matrix κ κ ℂ)) := tensor_right_le hV hM
      _ = M ⊗ₖ R + (b : ℂ) • (M ⊗ₖ (1 : Matrix κ κ ℂ)) := by
        simp only [Matrix.kronecker_add, Matrix.kronecker_smul]
      _ ≤ (L + (a : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ R + (b : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) :=
        add_le_add (tensor_left_le hU hRP) (scale_le hMone b hb)
      _ = L ⊗ₖ R + ((a : ℂ) • ((1 : Matrix ι ι ℂ) ⊗ₖ R) +
        (b : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)) := by
        simp only [Matrix.add_kronecker, Matrix.smul_kronecker, add_assoc]
      _ ≤ L ⊗ₖ R + ((a : ℂ) • (((1 - b : ℝ) : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)) +
        (b : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)) :=
        add_le_add_right (add_le_add_left (scale_le hRR a ha)
          ((b : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ))) (L ⊗ₖ R)
      _ = _ := by
        have hcoeff : a * (1 - b) + b = a + b - a * b := by ring
        rw [smul_smul, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hcoeff]

private theorem trace_order_nonnegative {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let R := CFC.sqrt A
  have hR : R.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hRR : R * R = A := by simpa only [R, pow_two] using CFC.sq_sqrt A hA.nonneg
  have hC : (R * B * R).PosSemidef := by
    simpa only [hR.isHermitian.eq] using hB.mul_mul_conjTranspose_same R
  have ht : 0 ≤ (R * B * R).trace :=
    Finset.sum_nonneg fun j _ => hC.diag_nonneg (i := j)
  rw [trace_mul_cycle, hRR] at ht
  exact (Complex.nonneg_iff.mp ht).1

private theorem trace_order_mono {J : Type*} [Fintype J] [DecidableEq J]
    {A B R : Matrix J J ℂ} (hR : R.PosSemidef) (h : A ≤ B) :
    (R * A).trace.re ≤ (R * B).trace.re := by
  have h := trace_order_nonnegative hR (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

private theorem trace_smul_real {J : Type*} [Fintype J] (ρ X : Matrix J J ℂ) (c : ℝ) :
    (ρ * ((c : ℂ) • X)).trace.re = c * (ρ * X).trace.re := by
  simp [Matrix.mul_smul, trace_smul, Complex.mul_re]

/-- A finite-error lower bound for the bipartite witness score in
Eq. (18). The local inequalities are Eq. (17), with budgets a and b.
The coefficient a+b-ab retains the exact second-order correction. -/
theorem bipartite_tuned_witness_lower_bound {S : Type*} [Fintype S]
    (P M : S → Matrix ι ι ℂ) (Q N : S → Matrix κ κ ℂ) (w : S → ℝ)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (a b : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hP : ∀ μ, (P μ).PosSemidef) (hQ : ∀ μ, (Q μ).PosSemidef) (hQ₁ : ∀ μ, Q μ ≤ 1)
    (hM : ∀ μ, (M μ).PosSemidef) (hM₁ : ∀ μ, M μ ≤ 1) (hN : ∀ μ, (N μ).PosSemidef)
    (hL : ∀ μ, ((1 - a : ℝ) : ℂ) • P μ ≤ M μ)
    (hR : ∀ μ, ((1 - b : ℝ) : ℂ) • Q μ ≤ N μ)
    (hU : ∀ μ, M μ ≤ ((1 - a : ℝ) : ℂ) • P μ + (a : ℂ) • (1 : Matrix ι ι ℂ))
    (hV : ∀ μ, N μ ≤ ((1 - b : ℝ) : ℂ) • Q μ + (b : ℂ) • (1 : Matrix κ κ ℂ))
    (hW : 0 ≤ (ρ * (∑ μ, (w μ : ℂ) • (P μ ⊗ₖ Q μ))).trace.re) :
    (a + b - a * b) * (∑ μ, if w μ < 0 then w μ else 0) ≤
      (ρ * (∑ μ, (w μ : ℂ) • (M μ ⊗ₖ N μ))).trace.re := by
  let c := (1 - a) * (1 - b)
  let d := a + b - a * b
  let x μ := (ρ * (P μ ⊗ₖ Q μ)).trace.re
  let y μ := (ρ * (M μ ⊗ₖ N μ)).trace.re
  have hscore (μ : S) : c * x μ ≤ y μ ∧ y μ ≤ c * x μ + d := by
    obtain ⟨hl, hu⟩ := tensor_error_interval (P μ) (M μ) (Q μ) (N μ) a b ha ha₁ hb hb₁
      (hP μ) (hQ μ) (hQ₁ μ) (hM μ) (hM₁ μ) (hN μ) (hL μ) (hR μ) (hU μ) (hV μ)
    constructor
    · simpa only [c, x, y, trace_smul_real] using trace_order_mono hρ hl
    · simpa [c, d, x, y, Matrix.mul_add, trace_add, Complex.add_re, trace_smul_real, htrace]
        using trace_order_mono hρ hu
  have hterm (μ : S) :
      c * (w μ * x μ) + d * (if w μ < 0 then w μ else 0) ≤ w μ * y μ := by
    by_cases hw : w μ < 0
    · rw [ite_eq_left hw]
      nlinarith [mul_le_mul_of_nonpos_left (hscore μ).2 hw.le]
    · rw [ite_eq_right hw, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hscore μ).1 (le_of_not_gt hw)]
  simp only [Matrix.mul_sum, trace_sum, Complex.re_sum, trace_smul_real] at hW ⊢
  change 0 ≤ ∑ μ, w μ * x μ at hW
  change d * (∑ μ, if w μ < 0 then w μ else 0) ≤ ∑ μ, w μ * y μ
  calc
    d * (∑ μ, if w μ < 0 then w μ else 0) ≤
        c * (∑ μ, w μ * x μ) + d * (∑ μ, if w μ < 0 then w μ else 0) := by
      have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁)
      linarith [mul_nonneg hc hW]
    _ = ∑ μ, (c * (w μ * x μ) + d * (if w μ < 0 then w μ else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun μ _ => hterm μ

omit [Fintype ι] in
private theorem targetProjector_posSemidef (i : ι) : (targetProjector i).PosSemidef := by
  rw [targetProjector, posSemidef_diagonal_iff]
  intro j
  split <;> simp

omit [Fintype ι] in
private theorem targetProjector_le_one (i : ι) : targetProjector i ≤ 1 := by
  rw [Matrix.le_iff, targetProjector, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro j
  split <;> simp

private theorem signTwirled_positive {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (signTwirled M).PosSemidef := by
  rw [signTwirled_eq_diagonal, posSemidef_diagonal_iff]
  exact fun i => hM.diag_nonneg (i := i)

private theorem signTwirled_le_one {A : Matrix ι ι ℂ} (hA : A ≤ 1) : signTwirled A ≤ 1 := by
  rw [signTwirled_eq_diagonal, Matrix.le_iff, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  simpa using (Matrix.le_iff.mp hA).diag_nonneg (i := i)

private theorem measurement_effect_le_one (M : ι → Matrix ι ι ℂ)
    (hM : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1) (i : ι) : M i ≤ 1 := by
  rw [Matrix.le_iff, ← hc, ← Finset.sum_erase_add (Finset.univ : Finset ι) M (Finset.mem_univ i),
    add_sub_cancel_right]
  exact posSemidef_sum _ fun j _ => hM j

/-- The discrete sign implementation gives the bipartite Eq. (18) bound
for measurements specified in the target computational bases. Each
term may use its own laboratory measurement and selected outcomes. -/
theorem bipartite_signTwirled_witness_lower_bound {S : Type*} [Fintype S]
    [Nonempty ι] [Nonempty κ]
    (L : S → ι → Matrix ι ι ℂ) (R : S → κ → Matrix κ κ ℂ)
    (i : S → ι) (j : S → κ) (w : S → ℝ)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hεL : (Fintype.card ι : ℝ) * ε ≤ 1)
    (hεR : (Fintype.card κ : ℝ) * ε ≤ 1)
    (hL : ∀ μ t, (L μ t).PosSemidef) (hR : ∀ μ t, (R μ t).PosSemidef)
    (hcL : ∀ μ, ∑ t, L μ t = 1) (hcR : ∀ μ, ∑ t, R μ t = 1)
    (hiL : ∀ μ, measurementInfidelity (L μ) ≤ ε) (hiR : ∀ μ, measurementInfidelity (R μ) ≤ ε)
    (hW : 0 ≤ (ρ * (∑ μ, (w μ : ℂ) • (targetProjector (i μ) ⊗ₖ targetProjector (j μ)))).trace.re) :
    let a := (Fintype.card ι : ℝ) * ε
    let b := (Fintype.card κ : ℝ) * ε
    (a + b - a * b) * (∑ μ, if w μ < 0 then w μ else 0) ≤
      (ρ * (∑ μ, (w μ : ℂ) • (signTwirled (L μ (i μ)) ⊗ₖ signTwirled (R μ (j μ))))).trace.re := by
  dsimp only
  have hLbounds μ := signTwirled_effect_bounds (L μ) (hL μ) (hcL μ) ε (hiL μ) (i μ)
  have hRbounds μ := signTwirled_effect_bounds (R μ) (hR μ) (hcR μ) ε (hiR μ) (j μ)
  exact bipartite_tuned_witness_lower_bound
    (fun μ => targetProjector (i μ)) (fun μ => signTwirled (L μ (i μ)))
    (fun μ => targetProjector (j μ)) (fun μ => signTwirled (R μ (j μ))) w ρ hρ htrace
    _ _ (mul_nonneg (by positivity) hε) hεL (mul_nonneg (by positivity) hε) hεR
    (fun μ => targetProjector_posSemidef (i μ)) (fun μ => targetProjector_posSemidef (j μ))
    (fun μ => targetProjector_le_one (j μ)) (fun μ => signTwirled_positive (hL μ (i μ)))
    (fun μ => signTwirled_le_one (measurement_effect_le_one (L μ) (hL μ) (hcL μ) (i μ)))
    (fun μ => signTwirled_positive (hR μ (j μ)))
    (fun μ => (hLbounds μ).1) (fun μ => (hRbounds μ).1)
    (fun μ => (hLbounds μ).2) (fun μ => (hRbounds μ).2) hW

end QatlibQuantumEntanglement.Papers.RandWit24
