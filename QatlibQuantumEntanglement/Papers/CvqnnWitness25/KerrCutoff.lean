module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Fock cutoff for the Kerr block

Shokou and Yeganeh, arXiv:2509.05924v1, Eq. (2), circuit in
Eq. (8) and the trace penalty in Eq. (9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvqnnWitness25

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- Phase of the number-squared generator at one photon number. -/
noncomputable def kerrPhase (κ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((κ * (n : ℝ) ^ 2 : ℝ) : ℂ))

/-- The exact diagonal number-basis restriction of the Kerr gate. -/
noncomputable def kerrGate (N : ℕ) (κ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n => kerrPhase κ n.val)

private theorem kerrPhase_norm (κ : ℝ) (n : ℕ) : ‖kerrPhase κ n‖ = 1 := by
  rw [kerrPhase, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, Real.exp_zero]

private theorem kerrPhase_mul_star (κ : ℝ) (n : ℕ) :
    kerrPhase κ n * star (kerrPhase κ n) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, kerrPhase_norm]
  simp

/-- The Kerr restriction in Eq. (2) is unitary at every finite Fock cutoff. -/
theorem kerrGate_unitary (N : ℕ) (κ : ℝ) : kerrGate N κ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kerrGate,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin N => kerrPhase κ i.val * star (kerrPhase κ i.val)) = fun _ => 1 :=
    funext fun i => kerrPhase_mul_star κ i.val
  simp only [Pi.star_apply, h, Matrix.diagonal_one]

/-- The cutoff Kerr gates add their strengths under composition. -/
theorem kerrGate_mul (N : ℕ) (κ ν : ℝ) :
    kerrGate N κ * kerrGate N ν = kerrGate N (κ + ν) := by
  rw [kerrGate, kerrGate, kerrGate, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  simp only [kerrPhase, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  ring

/-- Kerr evolution fixes the diagonal populations of any matrix in the number basis. -/
theorem kerrGate_population (N : ℕ) (κ : ℝ) (ρ : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    (kerrGate N κ * ρ * (kerrGate N κ)ᴴ) n n = ρ n n := by
  simp only [kerrGate, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  calc
    _ = ρ n n * (kerrPhase κ n.val * star (kerrPhase κ n.val)) := by ring
    _ = ρ n n := by rw [kerrPhase_mul_star, mul_one]

section TracePenalty

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The trace mass kept by compression equals the mass in the projection. -/
theorem compression_trace {P σ : Matrix I I ℂ} (hP : P * P = P) :
    (P * σ * P).trace = (P * σ).trace := by
  rw [Matrix.trace_mul_cycle, hP]

/-- For a trace-one positive input, the regularizer in Eq. (9) is the
square of the escaped mass, and that mass is in the unit interval. -/
theorem tracePenalty_eq_escapedMass_sq
    (U : Matrix.unitaryGroup I ℂ) {P ρ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hP : P.IsHermitian) (hP2 : P * P = P) :
    let σ := U.val * ρ * U.valᴴ
    let escaped := ((1 - P) * σ).trace.re
    (1 - (P * σ * P).trace.re) ^ 2 = escaped ^ 2 ∧ 0 ≤ escaped ∧ escaped ≤ 1 := by
  let σ := U.val * ρ * U.valᴴ
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose] at hU
  have hσ : σ.PosSemidef := hρ.mul_mul_conjTranspose_same U.val
  have ht : σ.trace = 1 := by
    change (U.val * ρ * U.valᴴ).trace = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, htrace]
  have hPpos : P.PosSemidef := by
    simpa only [hP.eq, hP2] using Matrix.posSemidef_conjTranspose_mul_self P
  have hQpos : (1 - P).PosSemidef := by
    have hgram : (1 - P)ᴴ * (1 - P) = (1 - P : Matrix I I ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
      calc
        _ = 1 - P - P + P * P := by noncomm_ring
        _ = _ := by rw [hP2]; abel
    rw [← hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hw : ((1 - P) * σ).trace.re = 1 - (P * σ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht, Complex.sub_re, Complex.one_re]
  have hpositive := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hPpos hσ)).1
  refine ⟨?_, (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hQpos hσ)).1, ?_⟩
  · rw [compression_trace hP2, hw]
  · rw [hw]
    exact sub_le_self _ hpositive

end TracePenalty

/-- Count the specified layer parameters from per-mode gates and pairs
of modes. A squeezer can use one real parameter or a complex parameter. -/
def layerParameterCount (modes squeezingParameters : ℕ) : ℕ :=
  modes + 2 * (modes * (modes - 1) / 2) +
    modes * squeezingParameters + 2 * modes + modes

/-- The two-layer parameter counts of Fig. 3 use one parameter per squeezer. -/
theorem twoLayer_parameterCounts :
    2 * layerParameterCount 2 1 = 24 ∧ 2 * layerParameterCount 3 1 = 42 ∧
      2 * layerParameterCount 2 2 = 28 ∧ 2 * layerParameterCount 3 2 = 48 := by
  decide

end QatlibQuantumEntanglement.Papers.CvqnnWitness25
