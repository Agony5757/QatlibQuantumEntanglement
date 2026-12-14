module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure polarization source family and Bell angle in Appendix B

ArXiv:2302.02472v2, p. 6, App. B, Eq. (B1).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullNetExp23

/-- Pure polarization source vector `cos(2θ) |HH⟩ + sin(2θ) |VV⟩` from App. B Eq. (B1),
indexed by `(HH, HV, VH, VV)`. -/
noncomputable def sourceVec (θ : ℝ) : Fin 4 → ℝ
  | 0 => Real.cos (2 * θ)
  | 1 => 0
  | 2 => 0
  | 3 => Real.sin (2 * θ)

/-- Target Bell state `|Φ⁺⟩ = (|HH⟩ + |VV⟩) / √2`. -/
noncomputable def bellPhiPlus : Fin 4 → ℝ
  | 0 => Real.sqrt 2 / 2
  | 1 => 0
  | 2 => 0
  | 3 => Real.sqrt 2 / 2

/-- Every source vector in Eq. (B1) is normalized. -/
theorem sourceVec_norm_sq (θ : ℝ) :
    (sourceVec θ 0) ^ 2 + (sourceVec θ 1) ^ 2 + (sourceVec θ 2) ^ 2 + (sourceVec θ 3) ^ 2 = 1 := by
  simp only [sourceVec]
  have h := Real.cos_sq_add_sin_sq (2 * θ)
  linarith

/-- The Bell state `|Φ⁺⟩` is attained at half-wave plate angle `θ = π / 8`. -/
theorem sourceVec_at_pi_div_eight : sourceVec (Real.pi / 8) = bellPhiPlus := by
  funext i
  fin_cases i
  · simp [sourceVec, bellPhiPlus]
    have h : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h, Real.cos_pi_div_four]
  · simp [sourceVec, bellPhiPlus]
  · simp [sourceVec, bellPhiPlus]
  · simp [sourceVec, bellPhiPlus]
    have h : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h, Real.sin_pi_div_four]

/-- Direct substitution at the printed reference angle `θ = π / 4` gives the product
state `|VV⟩` rather than `|Φ⁺⟩`. -/
theorem printed_pi_div_four_counterexample :
    sourceVec (Real.pi / 4) 0 = 0 ∧
      sourceVec (Real.pi / 4) 3 = 1 ∧
      sourceVec (Real.pi / 4) ≠ bellPhiPlus := by
  have h0 : sourceVec (Real.pi / 4) 0 = 0 := by
    simp only [sourceVec]
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h, Real.cos_pi_div_two]
  have h3 : sourceVec (Real.pi / 4) 3 = 1 := by
    simp only [sourceVec]
    have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h, Real.sin_pi_div_two]
  refine ⟨h0, h3, ?_⟩
  intro heq
  have h0' : sourceVec (Real.pi / 4) 0 = bellPhiPlus 0 := congrFun heq 0
  rw [h0] at h0'
  simp only [bellPhiPlus] at h0'
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

end QatlibQuantumEntanglement.Papers.FullNetExp23
