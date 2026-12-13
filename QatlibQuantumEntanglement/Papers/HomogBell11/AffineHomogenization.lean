module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogenizing an affine Bell expression

Wu et al., arXiv:1112.2827v1, Eqs. (7)–(10).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HomogBell11

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The general affine two-party expression in Eq. (7). -/
def affine (c : ℝ) (α : I → ℝ) (β : J → ℝ) (γ : I → J → ℝ)
    (a : I → ℝ) (b : J → ℝ) : ℝ :=
  c + (∑ i, α i * a i) + (∑ j, β j * b j) + ∑ i, ∑ j, γ i j * a i * b j

/-- The homogeneous expression with one new setting for each side. -/
noncomputable def homogeneous (c M : ℝ) (α : I → ℝ) (β : J → ℝ) (γ : I → J → ℝ)
    (a₀ b₀ : ℝ) (a : I → ℝ) (b : J → ℝ) : ℝ :=
  (c - M/2) * a₀ * b₀ + (∑ i, α i * a i * b₀) +
    (∑ j, β j * b j * a₀) + ∑ i, ∑ j, γ i j * a i * b j

/-- Pulling the two anchor signs out of a centered rephased affine score
gives the polynomial in Eq. (10). -/
theorem homogeneous_eq (c M : ℝ) (α : I → ℝ) (β : J → ℝ) (γ : I → J → ℝ)
    (a₀ b₀ : ℝ) (a : I → ℝ) (b : J → ℝ) (ha : a₀*a₀=1) (hb : b₀*b₀=1) :
    homogeneous c M α β γ a₀ b₀ a b =
      a₀ * b₀ * (affine c α β γ (fun i => a₀*a i) (fun j => b₀*b j) - M/2) := by
  unfold homogeneous affine
  simp only [mul_sub, mul_add, Finset.mul_sum]
  have hleft (i : I) : a₀*b₀*(α i*(a₀*a i)) = α i*a i*b₀ := by
    calc
      _ = (a₀*a₀)*(α i*a i*b₀) := by ring
      _ = _ := by rw [ha, one_mul]
  have hright (j : J) : a₀*b₀*(β j*(b₀*b j)) = β j*b j*a₀ := by
    calc
      _ = (b₀*b₀)*(β j*b j*a₀) := by ring
      _ = _ := by rw [hb, one_mul]
  have hpair (i : I) (j : J) : a₀*b₀*(γ i j*(a₀*a i)*(b₀*b j)) = γ i j*a i*b j := by
    calc
      _ = (a₀*a₀)*(b₀*b₀)*(γ i j*a i*b j) := by ring
      _ = _ := by rw [ha, hb, one_mul, one_mul]
  simp only [hleft, hright, hpair]
  ring

/-- Every deterministic sign assignment obeys the homogeneous absolute
bound provided the original local affine value lies between zero and M. -/
theorem homogeneous_abs_le (c M : ℝ) (α : I → ℝ) (β : J → ℝ) (γ : I → J → ℝ)
    (a₀ b₀ : ℝ) (a : I → ℝ) (b : J → ℝ) (ha₀ : |a₀| = 1) (hb₀ : |b₀| = 1)
    (ha : ∀ i, |a i| = 1) (hb : ∀ j, |b j| = 1)
    (hlocal : ∀ x y, (∀ i, |x i| = 1) → (∀ j, |y j| = 1) →
      0 ≤ affine c α β γ x y ∧ affine c α β γ x y ≤ M) :
    |homogeneous c M α β γ a₀ b₀ a b| ≤ M/2 := by
  have sq (x : ℝ) (h : |x| = 1) : x*x=1 := by
    have hh := congrArg (fun y : ℝ => y ^ 2) h
    change |x| ^ 2 = (1 : ℝ) ^ 2 at hh
    rw [sq_abs] at hh
    simpa [pow_two] using hh
  have h := hlocal (fun i => a₀*a i) (fun j => b₀*b j)
    (fun i => by rw [abs_mul, ha₀, ha i, one_mul])
    (fun j => by rw [abs_mul, hb₀, hb j, one_mul])
  rw [homogeneous_eq c M α β γ a₀ b₀ a b (sq a₀ ha₀) (sq b₀ hb₀),
    abs_mul, abs_mul, ha₀, hb₀, one_mul, one_mul, abs_le]
  constructor <;> linarith [h.1,h.2]

/-- With positive setting anchors an original endpoint attains the
homogeneous half-width. -/
theorem homogeneous_attained (c M : ℝ) (α : I → ℝ) (β : J → ℝ) (γ : I → J → ℝ)
    (a : I → ℝ) (b : J → ℝ) (h : affine c α β γ a b = M) :
    homogeneous c M α β γ 1 1 a b = M/2 := by
  rw [homogeneous_eq c M α β γ 1 1 a b (by ring) (by ring)]
  simp only [one_mul, h]
  ring

end QatlibQuantumEntanglement.Papers.HomogBell11
