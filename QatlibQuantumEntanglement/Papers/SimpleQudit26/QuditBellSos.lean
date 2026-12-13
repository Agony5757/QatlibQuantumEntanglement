module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The two-setting qudit Bell sum of squares

ArXiv:2602.08469v1, §II Theorem 1, Eqs. (11), (13)–(15) and (20).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SimpleQudit26

open Matrix
open scoped Kronecker

abbrev Op (I : Type*) := Matrix I I ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each Bob operator is the indicated linear combination of his two settings. -/
def mixed (a b : ℂ) (B D : Op J) : Op J := a • B + b • D

private theorem right_gram (a b c d : ℂ) (B D : Op J)
    (hB : Bᴴ * B = 1) (hD : Dᴴ * D = 1)
    (h₀ : star a * b + star c * d = 0) (h₁ : a * star b + c * star d = 0) :
    (mixed a b B D)ᴴ * mixed a b B D + (mixed c d B D)ᴴ * mixed c d B D =
      (star a * a + star b * b + star c * c + star d * d) • 1 := by
  calc
    _ = (star a * a + star b * b + star c * c + star d * d) • (1 : Op J) +
        (star a * b + star c * d) • (Bᴴ * D) +
        (a * star b + c * star d) • (Dᴴ * B) := by
      simp only [mixed, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hB, hD]
      module
    _ = _ := by rw [h₀, h₁, zero_smul, zero_smul, add_zero, add_zero]

private theorem left_gram (a b c d : ℂ) (B D : Op J)
    (hB : B * Bᴴ = 1) (hD : D * Dᴴ = 1)
    (h₀ : star a * b + star c * d = 0) (h₁ : a * star b + c * star d = 0) :
    mixed a b B D * (mixed a b B D)ᴴ + mixed c d B D * (mixed c d B D)ᴴ =
      (star a * a + star b * b + star c * c + star d * d) • 1 := by
  calc
    _ = (star a * a + star b * b + star c * c + star d * d) • (1 : Op J) +
        (a * star b + c * star d) • (B * Dᴴ) +
        (star a * b + star c * d) • (D * Bᴴ) := by
      simp only [mixed, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hB, hD]
      module
    _ = _ := by rw [h₀, h₁, zero_smul, zero_smul, add_zero, add_zero]

private theorem residual_pair (T : Op I) :
    (1-T)ᴴ * (1-T) + (1-T) * (1-T)ᴴ =
      (2 : ℂ) • (1 : Op I) - (2 : ℂ) • (T+Tᴴ) + (Tᴴ*T + T*Tᴴ) := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, two_smul]
  noncomm_ring

/-- The Bell operator equals the scalar envelope minus the four
nullifier squares for arbitrary finite unitary matrices of the two parties. -/
theorem bell_sos (a b c d : ℂ) (A₀ A₁ : Op I) (B₀ B₁ : Op J)
    (hA₀ : A₀ᴴ*A₀=1 ∧ A₀*A₀ᴴ=1) (hA₁ : A₁ᴴ*A₁=1 ∧ A₁*A₁ᴴ=1)
    (hB₀ : B₀ᴴ*B₀=1 ∧ B₀*B₀ᴴ=1) (hB₁ : B₁ᴴ*B₁=1 ∧ B₁*B₁ᴴ=1)
    (h₁ : a * star b + c * star d = 0) :
    let T₀ := A₀ ⊗ₖ mixed a b B₀ B₁
    let T₁ := A₁ ⊗ₖ mixed c d B₀ B₁
    let L₀ := 1 - T₀
    let L₁ := 1 - T₁
    (T₀ + T₀ᴴ) + (T₁ + T₁ᴴ) =
      (2 + (star a * a + star b * b + star c * c + star d * d)) • (1 : Op (I × J)) -
        (1 / 2 : ℂ) • ((L₀ᴴ*L₀ + L₀*L₀ᴴ) + (L₁ᴴ*L₁ + L₁*L₁ᴴ)) := by
  have h₀ : star a * b + star c * d = 0 := by
    simpa using congrArg (starRingEnd ℂ) h₁
  let C₀ := mixed a b B₀ B₁
  let C₁ := mixed c d B₀ B₁
  let T₀ := A₀ ⊗ₖ C₀
  let T₁ := A₁ ⊗ₖ C₁
  let k := star a * a + star b * b + star c * c + star d * d
  change (T₀ + T₀ᴴ) + (T₁ + T₁ᴴ) = (2+k) • (1 : Op (I × J)) - (1/2:ℂ) •
    (((1-T₀)ᴴ*(1-T₀)+(1-T₀)*(1-T₀)ᴴ)+((1-T₁)ᴴ*(1-T₁)+(1-T₁)*(1-T₁)ᴴ))
  have hr : T₀ᴴ * T₀ + T₁ᴴ * T₁ = k • 1 := by
    dsimp only [T₀, T₁]
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA₀.1, hA₁.1,
      ← Matrix.kronecker_add]
    change (1 : Op I) ⊗ₖ ((mixed a b B₀ B₁)ᴴ * mixed a b B₀ B₁ +
      (mixed c d B₀ B₁)ᴴ * mixed c d B₀ B₁) = _
    rw [right_gram a b c d B₀ B₁ hB₀.1 hB₁.1 h₀ h₁, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  have hl : T₀ * T₀ᴴ + T₁ * T₁ᴴ = k • 1 := by
    dsimp only [T₀, T₁]
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA₀.2, hA₁.2,
      ← Matrix.kronecker_add]
    change (1 : Op I) ⊗ₖ (mixed a b B₀ B₁ * (mixed a b B₀ B₁)ᴴ +
      mixed c d B₀ B₁ * (mixed c d B₀ B₁)ᴴ) = _
    rw [left_gram a b c d B₀ B₁ hB₀.2 hB₁.2 h₀ h₁, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  rw [residual_pair, residual_pair]
  have htotal : (T₀ᴴ*T₀ + T₀*T₀ᴴ) + (T₁ᴴ*T₁ + T₁*T₁ᴴ) = (k+k) • 1 := by
    rw [add_add_add_comm, hr, hl]
    exact (add_smul k k 1).symm
  have regroup :
      ((2 : ℂ) • (1 : Op (I × J)) - (2 : ℂ) • (T₀+T₀ᴴ) + (T₀ᴴ*T₀ + T₀*T₀ᴴ)) +
        ((2 : ℂ) • (1 : Op (I × J)) - (2 : ℂ) • (T₁+T₁ᴴ) + (T₁ᴴ*T₁ + T₁*T₁ᴴ)) =
      ((2 : ℂ) • (1 : Op (I × J)) - (2 : ℂ) • (T₀+T₀ᴴ)) +
        ((2 : ℂ) • (1 : Op (I × J)) - (2 : ℂ) • (T₁+T₁ᴴ)) +
        ((T₀ᴴ*T₀ + T₀*T₀ᴴ) + (T₁ᴴ*T₁ + T₁*T₁ᴴ)) := add_add_add_comm _ _ _ _
  rw [regroup, htotal]
  module

/-- With α = δ = 1 and β = γ = 0, each of the identically
printed Eqs. (17) and (18) gives twice the identity, so Eq. (19)
fails even for three-dimensional unitary settings. -/
theorem printed_cross_terms_counterexample (B₀ B₁ : Op (Fin 3))
    (hB₀ : B₀ᴴ * B₀ = 1) (hB₁ : B₁ᴴ * B₁ = 1) :
    let X := (1 : Op (Fin 3)) ⊗ₖ
      ((mixed 1 0 B₀ B₁)ᴴ * mixed 1 0 B₀ B₁ + (mixed 0 1 B₀ B₁)ᴴ * mixed 0 1 B₀ B₁)
    X + X ≠ (2 : ℂ) • (1 : Op (Fin 3 × Fin 3)) := by
  dsimp only
  simp only [mixed, one_smul, zero_smul, add_zero, zero_add, hB₀, hB₁,
    Matrix.kronecker_add, Matrix.one_kronecker_one]
  intro heq
  have h := congrArg (fun M : Op (Fin 3 × Fin 3) => M (0,0) (0,0)) heq
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  norm_num at h

end QatlibQuantumEntanglement.Papers.SimpleQudit26
