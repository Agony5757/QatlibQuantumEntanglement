module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact Pauli-correlation contraction by the bilateral channel

Zhang, Luo, and Huang, arXiv:2210.14447v1, Lemma 1 and its two-qubit channel expansions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Bilateral22

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open scoped Kronecker

/-- Complex matrices on the two measured qubits. -/
abbrev PairMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- A two-axis Pauli mixture as printed in the source's sequential state update. -/
def channel {I : Type*} [Fintype I] (X Z ρ : Matrix I I ℂ) (a b c : ℂ) : Matrix I I ℂ :=
  a • ρ + b • (X * ρ * X) + c • (Z * ρ * Z)

/-- The signed conjugation eigenvalues determine the exact updated trace. -/
theorem trace_channel {I : Type*} [Fintype I] (X Z ρ O : Matrix I I ℂ) (a b c s t : ℂ)
    (hX : X * O * X = s • O) (hZ : Z * O * Z = t • O) :
    (channel X Z ρ a b c * O).trace = (a + b*s + c*t) * (ρ * O).trace := by
  have cyclic (A : Matrix I I ℂ) :
      ((A * ρ * A) * O).trace = (ρ * (A * O * A)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [channel, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    cyclic, hX, hZ, Matrix.mul_smul, smul_eq_mul]
  ring

private theorem neg_left (A B : Matrix (Fin 2) (Fin 2) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private theorem neg_right (A B : Matrix (Fin 2) (Fin 2) ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private theorem x_x_x : pauliX * pauliX * pauliX = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private theorem z_x_z : pauliZ * pauliX * pauliZ = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem x_z_x : pauliX * pauliZ * pauliX = -pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem z_z_z : pauliZ * pauliZ * pauliZ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The channel applied to the left side with the source's angular weights. -/
noncomputable def aliceChannel (θ : ℝ) (ρ : PairMatrix) : PairMatrix :=
  channel (pauliX ⊗ₖ 1) (pauliZ ⊗ₖ 1) ρ (1/2)
    ((Real.cos θ ^ 2 / 2 : ℝ) : ℂ) ((Real.sin θ ^ 2 / 2 : ℝ) : ℂ)

/-- The right channel with attenuation parameter `s=√(1-γ²)`. -/
noncomputable def bobChannel (s : ℂ) (ρ : PairMatrix) : PairMatrix :=
  channel (1 ⊗ₖ pauliX) (1 ⊗ₖ pauliZ) ρ ((2+s)/4) (1/4) ((1-s)/4)

/-- The source's successive channels contract the XX correlation by
the product of the two reported measurement factors. -/
theorem bilateral_xx (θ : ℝ) (s : ℂ) (ρ : PairMatrix) :
    (aliceChannel θ (bobChannel s ρ) * (pauliX ⊗ₖ pauliX)).trace =
      ((1+s)/2) * (Real.cos θ ^ 2 : ℝ) * (ρ * (pauliX ⊗ₖ pauliX)).trace := by
  unfold aliceChannel bobChannel
  have hx : (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliX ⊗ₖ pauliX) *
      (pauliX ⊗ₖ 1) = (1 : ℂ) • (pauliX ⊗ₖ pauliX) := by
    simp [← Matrix.mul_kronecker_mul, x_x_x]
  have hz : (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliX ⊗ₖ pauliX) *
      (pauliZ ⊗ₖ 1) = (-1 : ℂ) • (pauliX ⊗ₖ pauliX) := by
    simp [← Matrix.mul_kronecker_mul, z_x_z, neg_left]
  have hx' : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) * (pauliX ⊗ₖ pauliX) *
      (1 ⊗ₖ pauliX) = (1 : ℂ) • (pauliX ⊗ₖ pauliX) := by
    simp [← Matrix.mul_kronecker_mul, x_x_x]
  have hz' : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * (pauliX ⊗ₖ pauliX) *
      (1 ⊗ₖ pauliZ) = (-1 : ℂ) • (pauliX ⊗ₖ pauliX) := by
    simp [← Matrix.mul_kronecker_mul, z_x_z, neg_right]
  rw [trace_channel _ _ _ _ _ _ _ _ _ hx hz, trace_channel _ _ _ _ _ _ _ _ _ hx' hz']
  have h := congrArg (fun r : ℝ => (r : ℂ)) (Real.sin_sq_add_cos_sq θ)
  push_cast at h ⊢
  linear_combination
    (-((1+s)/4) * (ρ * (pauliX ⊗ₖ pauliX)).trace) * h

/-- The second longitudinal correlation is contracted by one half of
the sine-squared angular factor, independently of right sharpness. -/
theorem bilateral_zz (θ : ℝ) (s : ℂ) (ρ : PairMatrix) :
    (aliceChannel θ (bobChannel s ρ) * (pauliZ ⊗ₖ pauliZ)).trace =
      (1/2 : ℂ) * (Real.sin θ ^ 2 : ℝ) * (ρ * (pauliZ ⊗ₖ pauliZ)).trace := by
  unfold aliceChannel bobChannel
  have hx : (pauliX ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliZ ⊗ₖ pauliZ) *
      (pauliX ⊗ₖ 1) = (-1 : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    simp [← Matrix.mul_kronecker_mul, x_z_x, neg_left]
  have hz : (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliZ ⊗ₖ pauliZ) *
      (pauliZ ⊗ₖ 1) = (1 : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    simp [← Matrix.mul_kronecker_mul, z_z_z]
  have hx' : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX) * (pauliZ ⊗ₖ pauliZ) *
      (1 ⊗ₖ pauliX) = (-1 : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    simp [← Matrix.mul_kronecker_mul, x_z_x, neg_right]
  have hz' : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) *
      (1 ⊗ₖ pauliZ) = (1 : ℂ) • (pauliZ ⊗ₖ pauliZ) := by
    simp [← Matrix.mul_kronecker_mul, z_z_z]
  rw [trace_channel _ _ _ _ _ _ _ _ _ hx hz, trace_channel _ _ _ _ _ _ _ _ _ hx' hz']
  have h := congrArg (fun r : ℝ => (r : ℂ)) (Real.sin_sq_add_cos_sq θ)
  push_cast at h ⊢
  linear_combination (-((ρ * (pauliZ ⊗ₖ pauliZ)).trace)/4) * h

end QatlibQuantumEntanglement.Papers.Bilateral22
