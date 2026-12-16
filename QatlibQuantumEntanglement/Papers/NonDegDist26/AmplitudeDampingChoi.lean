module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitude-damping Kraus operators and normalized Choi matrix

ArXiv:2603.23417v1, §I Eqs. (4)–(5): the qubit amplitude-damping Kraus operators `E₀, E₁`, the
exact normalized Choi matrix `ρ_{RB}^{(γ)}`, its Hermitian/unit-trace/positive-semidefinite
properties, and the trace preservation of the flagged mixture `ρ_{RBF}^N`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NonDegDist26

open Matrix

/-- Qubit amplitude-damping Kraus operator `E₀ = |0⟩⟨0| + √(1 - γ) |1⟩⟨1|`. -/
noncomputable def adKraus0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, Real.sqrt (1 - γ)]

/-- Qubit amplitude-damping Kraus operator `E₁ = √γ |0⟩⟨1|`. -/
noncomputable def adKraus1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Real.sqrt γ; 0, 0]

/-- Trace-preservation (CPTP completeness) `E₀ᵀ E₀ + E₁ᵀ E₁ = I` for `γ ∈ [0, 1]`. -/
theorem adKraus_complete {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (adKraus0 γ)ᵀ * adKraus0 γ + (adKraus1 γ)ᵀ * adKraus1 γ = 1 := by
  have hsq0 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ :=
    Real.mul_self_sqrt (by linarith)
  have hsq1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt h0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adKraus0, adKraus1, Matrix.mul_apply, Fin.sum_univ_two, hsq0, hsq1]

/-- Normalized Choi state `ρ_{RB}^{(γ)}` of Eq. (5) in the computational basis
`{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
noncomputable def adChoi (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 0, 0, Real.sqrt (1 - γ);
                   0, 0, 0, 0;
                   0, 0, γ, 0;
                   Real.sqrt (1 - γ), 0, 0, 1 - γ]

/-- `adChoi γ` is symmetric (Hermitian). -/
theorem adChoi_symmetric (γ : ℝ) : (adChoi γ)ᵀ = adChoi γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adChoi]

/-- `adChoi γ` has unit trace for every `γ`. -/
theorem adChoi_trace (γ : ℝ) : (adChoi γ).trace = 1 := by
  simp [adChoi, Matrix.trace, Fin.sum_univ_four]
  ring

/-- Quadratic form of `adChoi γ` splits as a sum of squares, proving positive semidefiniteness
for every `γ ∈ [0, 1]`. -/
theorem adChoi_quadForm_eq (γ : ℝ) (h1 : γ ≤ 1) (v : Fin 4 → ℝ) :
    (∑ i, ∑ j, v i * adChoi γ i j * v j) =
      (1 / 2 : ℝ) * ((v 0 + Real.sqrt (1 - γ) * v 3) ^ 2 + γ * (v 2) ^ 2) := by
  have hsq : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  simp [adChoi, Fin.sum_univ_four]
  linear_combination -(1 / 2 : ℝ) * (v 3) ^ 2 * hsq

/-- For every `γ ∈ [0, 1]` and vector `v : Fin 4 → ℝ`, `vᵀ ρ_{RB}^{(γ)} v ≥ 0`. -/
theorem adChoi_quadForm_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (v : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * adChoi γ i j * v j := by
  rw [adChoi_quadForm_eq γ h1 v]
  positivity

/-- Eq. (4) flagged mixture trace: `p · Tr(ρ_{RB}^{(γ₀)}) + (1 - p) · Tr(ρ_{RB}^{(γ₁)}) = 1`. -/
theorem flagged_mixture_trace (p γ₀ γ₁ : ℝ) :
    p * (adChoi γ₀).trace + (1 - p) * (adChoi γ₁).trace = 1 := by
  rw [adChoi_trace, adChoi_trace]
  ring

end QatlibQuantumEntanglement.Papers.NonDegDist26
