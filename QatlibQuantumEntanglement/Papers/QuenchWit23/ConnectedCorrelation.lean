module

public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A connected correlator on separable inputs

Ghosh and Bose, arXiv:2307.03735v2, Eqs. (4), (9), (11), and (15).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuenchWit23

open Matrix
open scoped Kronecker

variable {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
variable [DecidableEq A] [DecidableEq B]

/-- The numerator of Eq. (4), in the basis in which the operators are measured. -/
def connected (ρ : Matrix (A × B) (A × B) ℂ) (M : Matrix A A ℂ) (N : Matrix B B ℂ) : ℂ :=
  (ρ * (M ⊗ₖ N)).trace - (ρ * (M ⊗ₖ 1)).trace * (ρ * (1 ⊗ₖ N)).trace

/-- The separable mixture identity in Eq. (9), with the local traces
normalized and the weights unrestricted by positivity for this identity. -/
theorem connected_productMixture
    (p : S → ℂ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ)
    (hX : ∀ i, (X i).trace = 1) (hY : ∀ i, (Y i).trace = 1)
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    connected (∑ i, p i • (X i ⊗ₖ Y i)) M N =
      (∑ i, p i * ((X i * M).trace * (Y i * N).trace)) -
        (∑ i, p i * (X i * M).trace) * (∑ i, p i * (Y i * N).trace) := by
  simp only [connected, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, smul_eq_mul, hX, hY, one_mul, mul_one]

/-- A single fixed local expectation on every mixture component cancels
the measured connected correlator. This is the cancellation after Eq. (15). -/
theorem connected_productMixture_eq_zero
    (p : S → ℂ) (X : S → Matrix A A ℂ) (Y : S → Matrix B B ℂ)
    (hX : ∀ i, (X i).trace = 1) (hY : ∀ i, (Y i).trace = 1)
    (hp : ∑ i, p i = 1) (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (c : ℂ) (hfixed : ∀ i, (X i * M).trace = c) :
    connected (∑ i, p i • (X i ⊗ₖ Y i)) M N = 0 := by
  rw [connected_productMixture p X Y hX hY]
  simp only [hfixed, ← Finset.sum_mul, hp, one_mul]
  apply sub_eq_zero.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A normalized product state has zero connected correlator. -/
theorem connected_product_eq_zero (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.trace = 1) (hY : Y.trace = 1) (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    connected (X ⊗ₖ Y) M N = 0 := by
  simp [connected, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hX, hY]

omit [DecidableEq A] in
/-- A Hermitian-compatible transpose symmetry gives zero expectation
against an antisymmetric observable. The source applies this to real local factors. -/
theorem trace_mul_eq_zero_of_transpose_symmetry
    (X M : Matrix A A ℂ) (hX : Xᵀ = X) (hM : Mᵀ = -M) : (X * M).trace = 0 := by
  have h : (X * M).trace = -(X * M).trace := by
    calc
      (X * M).trace = (Xᵀ * Mᵀ).trace := (Matrix.trace_transpose_mul X M).symm
      _ = -(X * M).trace := by rw [hX, hM, Matrix.mul_neg, Matrix.trace_neg]
  have htwo : (2 : ℂ) * (X * M).trace = 0 := by
    rw [two_mul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private def quarterTurnCore : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; -Complex.I, 1]

/-- The one-site rotation printed in Eq. (11). -/
noncomputable def quarterTurn : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (!![1, -Complex.I; -Complex.I, 1] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The measured computational-basis observable for a single qubit. -/
def qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private theorem quarterTurn_conj_product (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    quarterTurnᴴ * Z * quarterTurn = (1 / 2 : ℂ) • (quarterTurnCoreᴴ * Z * quarterTurnCore) := by
  let r := (Real.sqrt 2)⁻¹
  have hr : r * r = 1 / 2 := by
    dsimp [r]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hconj : star (r : ℂ) = (r : ℂ) := by simp
  have hrC : (r : ℂ) * (r : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hr]
    norm_num
  have heq : quarterTurn = (r : ℂ) • quarterTurnCore := rfl
  rw [heq, Matrix.conjTranspose_smul, hconj, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hrC]

private theorem adjoint_quarterTurn_mul_quarterTurn :
    quarterTurnᴴ * quarterTurn = 1 := by
  have h := quarterTurn_conj_product 1
  simp only [Matrix.mul_one] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurnCore, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      smul_eq_mul, Complex.I_mul_I, Matrix.one_fin_two]

/-- Pulling the computational-basis measurement back through this quench
gives the antisymmetric Pauli observable on the input. -/
theorem quarterTurn_pullback_Z :
    quarterTurnᴴ * qubitZ * quarterTurn = !![0, -Complex.I; Complex.I, 0] := by
  rw [quarterTurn_conj_product]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurnCore, qubitZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      smul_eq_mul, Complex.I_mul_I] <;> ring

/-- Equation (15) at zero observable offset for the concrete one-site
quarter turn and a transposition-symmetric local input. -/
theorem trace_quarterTurn_Z_eq_zero (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᵀ = X) :
    (quarterTurn * X * quarterTurnᴴ * qubitZ).trace = 0 := by
  have hcyclic :
      (quarterTurn * X * quarterTurnᴴ * qubitZ).trace =
        (X * (quarterTurnᴴ * qubitZ * quarterTurn)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyclic, quarterTurn_pullback_Z]
  apply trace_mul_eq_zero_of_transpose_symmetry X _ hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The one-qubit-per-site real separable class has zero connected
computational-basis correlator after the paper's concrete rotation. -/
theorem connected_quarterTurn_real_mixture_eq_zero
    (p : S → ℂ) (X Y : S → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ i, (X i).trace = 1) (hY : ∀ i, (Y i).trace = 1)
    (hp : ∑ i, p i = 1) (hreal : ∀ i, (X i)ᵀ = X i) :
    connected (∑ i, p i • ((quarterTurn * X i * quarterTurnᴴ) ⊗ₖ
      (quarterTurn * Y i * quarterTurnᴴ))) qubitZ qubitZ = 0 := by
  have htrace (T : Matrix (Fin 2) (Fin 2) ℂ) :
      (quarterTurn * T * quarterTurnᴴ).trace = T.trace := by
    rw [Matrix.trace_mul_cycle, adjoint_quarterTurn_mul_quarterTurn, Matrix.one_mul]
  exact connected_productMixture_eq_zero p _ _ (fun i => (htrace _).trans (hX i))
    (fun i => (htrace _).trans (hY i)) hp _ _ 0
    (fun i => trace_quarterTurn_Z_eq_zero _ (hreal i))

end QatlibQuantumEntanglement.Papers.QuenchWit23
