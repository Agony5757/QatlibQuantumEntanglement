module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ideal single-neutron states and exact witness intervals

ArXiv:1212.0972v2, preparation and measurement sections and Tables I–II. The effective W labels
are `|101⟩,|011⟩,|002⟩`; the GHZ labels are `|101⟩,|010⟩`. The nonlinear witness validity is used
only through its logical detection interface, since the criteria are adapted from earlier work.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.NeutronGme13

/-- Effective W-state amplitudes, including the `exp(iπ/2)=i` phase on `|011⟩`. -/
noncomputable def wState (a b c : ℝ) : Fin 3 → ℂ := ![a, Complex.I * b, c]

/-- Effective GHZ-state amplitudes, including the phase on `|101⟩`. -/
noncomputable def ghzState (d e : ℝ) : Fin 2 → ℂ := ![Complex.I * d, e]

theorem wState_normSq (a b c : ℝ) :
    (∑ i : Fin 3, Complex.normSq (wState a b c i)) = a ^ 2 + b ^ 2 + c ^ 2 := by
  norm_num [wState, Fin.sum_univ_three, Complex.normSq]
  ring

theorem ghzState_normSq (d e : ℝ) :
    (∑ i : Fin 2, Complex.normSq (ghzState d e i)) = d ^ 2 + e ^ 2 := by
  norm_num [ghzState, Fin.sum_univ_two, Complex.normSq]
  ring

theorem wState_normalized {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (∑ i : Fin 3, Complex.normSq (wState a b c i)) = 1 := by
  rw [wState_normSq, h]

theorem ghzState_normalized {d e : ℝ} (h : d ^ 2 + e ^ 2 = 1) :
    (∑ i : Fin 2, Complex.normSq (ghzState d e i)) = 1 := by
  rw [ghzState_normSq, h]

theorem symmetric_amplitude_sq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem asymmetric_large_amplitude_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem symmetric_w_normalized :
    (∑ i : Fin 3, Complex.normSq
      (wState (1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3) i)) = 1 := by
  apply wState_normalized
  rw [symmetric_amplitude_sq]
  norm_num

theorem asymmetric_w_normalized :
    (∑ i : Fin 3, Complex.normSq
      (wState (1 / Real.sqrt 2) (1 / 2) (1 / 2) i)) = 1 := by
  apply wState_normalized
  rw [asymmetric_large_amplitude_sq]
  norm_num

theorem ghz_normalized :
    (∑ i : Fin 2, Complex.normSq
      (ghzState (1 / Real.sqrt 2) (1 / Real.sqrt 2) i)) = 1 := by
  apply ghzState_normalized
  rw [asymmetric_large_amplitude_sq]
  norm_num

/-- Squared amplitudes before the stochastic absorber: path II has weight `1/2`, path I has two
branches of weight `1/4` each. -/
theorem asymmetric_branch_weights :
    (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 ∧
      (1 / Real.sqrt 2 * (1 / Real.sqrt 2) : ℝ) ^ 2 = 1 / 4 := by
  rw [asymmetric_large_amplitude_sq]
  constructor
  · rfl
  · rw [show (1 / Real.sqrt 2 : ℝ) = 1 / Real.sqrt 2 by rfl]
    have h : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := asymmetric_large_amplitude_sq
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

/-- Halving the path-II weight and renormalizing gives three equal weights `1/3`. -/
theorem absorber_symmetric_weights :
    ((1 / 2 : ℝ) / 2) / (3 / 4 : ℝ) = 1 / 3 ∧
      (1 / 4 : ℝ) / (3 / 4 : ℝ) = 1 / 3 := by
  norm_num

/-- Reconstructed coherence magnitude `|rho_011,101|`. -/
noncomputable def coherenceAB (c cref : ℝ) : ℝ := (c / cref) / 2

/-- Reconstructed coherence magnitude `|rho_002,101|`. -/
noncomputable def coherenceAC (c cref ab : ℝ) : ℝ := c / cref - ab

/-- Reconstructed coherence magnitude `|rho_002,011|`. -/
noncomputable def coherenceBC (c : ℝ) : ℝ := c / 2

theorem coherenceAB_reconstruction (c cref : ℝ) : 2 * coherenceAB c cref = c / cref := by
  unfold coherenceAB
  ring

theorem coherenceAC_reconstruction (c cref ab : ℝ) :
    coherenceAC c cref ab + ab = c / cref := by
  unfold coherenceAC
  ring

theorem coherenceBC_reconstruction (c : ℝ) : 2 * coherenceBC c = c := by
  unfold coherenceBC
  ring

/-- Logical interface of a nonlinear biseparability criterion. -/
def DetectsGME {α : Type*} (biseparable : α → Prop) (witness : α → ℝ) : Prop :=
  ∀ ρ, biseparable ρ → witness ρ ≤ 0

theorem not_biseparable_of_positive_witness {α : Type*} {biseparable : α → Prop}
    {witness : α → ℝ} (h : DetectsGME biseparable witness) {ρ : α} (hp : 0 < witness ρ) :
    ¬ biseparable ρ := by
  intro hb
  exact (not_lt_of_ge (h ρ hb)) hp

theorem noiseless_witness_intervals_positive :
    0 < (49 : ℝ) / 100 - 1 / 100 ∧
    0 < (47 : ℝ) / 100 - 3 / 100 ∧
    0 < (46 : ℝ) / 100 - 2 / 100 := by
  norm_num

theorem noisy_gme_witnesses_not_positive :
    (-4 : ℝ) / 100 + 2 / 100 < 0 ∧ (-1 : ℝ) / 100 + 1 / 100 ≤ 0 := by
  norm_num

theorem noisy_three_separability_violations_positive :
    0 < (31 : ℝ) / 100 - 1 / 100 ∧ 0 < (11 : ℝ) / 100 - 1 / 100 := by
  norm_num

theorem reported_fidelity_lower_endpoints_positive :
    0 < (985 : ℝ) / 1000 - 11 / 1000 ∧
    0 < (987 : ℝ) / 1000 - 29 / 1000 ∧
    0 < (948 : ℝ) / 1000 - 22 / 1000 := by
  norm_num

end QatlibQuantumEntanglement.Papers.NeutronGme13
