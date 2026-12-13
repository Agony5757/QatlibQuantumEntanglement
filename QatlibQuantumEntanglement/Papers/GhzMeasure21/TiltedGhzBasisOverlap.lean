module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complement-pair overlaps of the tilted GHZ reference family

ArXiv:2112.13239v1, p. 5, the family preceding the notation GSMθ.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GhzMeasure21

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Complement every bit of the measurement label. -/
def complement (r : J → Bool) : J → Bool := fun i => !r i

omit [Fintype J] [DecidableEq J] in
private theorem complement_twice (r : J → Bool) : complement (complement r) = r := by
  funext i
  simp [complement]

omit [Fintype J] [DecidableEq J] in
private theorem complement_ne [Nonempty J] (r : J → Bool) : complement r ≠ r := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty J›
  have he := congrFun h i
  cases hbit : r i <;> simp [complement, hbit] at he

/-- The printed GHZ amplitudes with a parameterized sign function. -/
noncomputable def amplitude (phase : (J → Bool) → ℝ) (c s : ℝ)
    (label coordinate : J → Bool) : ℝ :=
  if coordinate = label then phase label * c else if coordinate = complement label then s else 0

/-- The inner product of a label and its complement depends on the sum of
their phases, with no contributions from other coordinates. -/
theorem complement_overlap [Nonempty J] (phase : (J → Bool) → ℝ) (c s : ℝ) (r : J → Bool) :
    (∑ u, amplitude phase c s r u * amplitude phase c s (complement r) u) =
      c*s*(phase r + phase (complement r)) := by
  have hn := complement_ne r
  have hpoint (u : J → Bool) :
      amplitude phase c s r u * amplitude phase c s (complement r) u =
        (if u = r then phase r*c*s else 0) +
        (if u = complement r then s*(phase (complement r)*c) else 0) := by
    by_cases hu : u = r
    · subst u
      simp [amplitude, complement_twice, Ne.symm hn]
    · by_cases huv : u = complement r
      · subst u
        simp [amplitude, hn]
      · simp [amplitude, hu, huv]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- Choosing opposite phases on complementary labels gives orthogonality
for those two tilted reference vectors. -/
theorem complementary_orthogonal [Nonempty J] (phase : (J → Bool) → ℝ)
    (c s : ℝ) (r : J → Bool) (h : phase (complement r) = -phase r) :
    (∑ u, amplitude phase c s r u * amplitude phase c s (complement r) u) = 0 := by
  rw [complement_overlap, h, add_neg_cancel, mul_zero]

/-- This is the parity phase printed in the definition of the tilted GSM. -/
def printedPhase (r : J → Bool) : ℝ :=
  (-1 : ℝ) ^ ∑ i, if r i then 1 else 0

/-- On four sites the all-zero and all-one labels have the same printed
phase, giving a nonzero overlap whenever both Schmidt amplitudes are nonzero. -/
theorem printed_four_site_overlap (c s : ℝ) :
    let r : Fin 4 → Bool := fun _ => false
    (∑ u, amplitude printedPhase c s r u * amplitude printedPhase c s (complement r) u) = 2*c*s := by
  dsimp only
  rw [complement_overlap]
  norm_num [printedPhase, complement]
  ring

/-- At the allowed endpoint π/4 the two printed four-site outcomes give
inner product one, violating orthogonality at that endpoint. -/
theorem printed_endpoint_overlap :
    let r : Fin 4 → Bool := fun _ => false
    let c := Real.cos (Real.pi / 4)
    let s := Real.sin (Real.pi / 4)
    (∑ u, amplitude printedPhase c s r u * amplitude printedPhase c s (complement r) u) = 1 := by
  dsimp only
  rw [printed_four_site_overlap, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination hs / 2

end QatlibQuantumEntanglement.Papers.GhzMeasure21
