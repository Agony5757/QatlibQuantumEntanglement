module

public import QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The three-setting two-qubit inequality

Collins and Gisin, arXiv:quant-ph/0306129v2, Eqs. (19)–(20).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CollinsGisin03

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open scoped Kronecker

/-- The nonsymmetrically normalized I3322 value from the source table. -/
def value (a b : Fin 3 → ℝ) (p : Fin 3 → Fin 3 → ℝ) : ℝ :=
  -2 * a 0 - a 1 - b 0 +
    (p 0 0 + p 0 1 + p 0 2) + (p 1 0 + p 1 1 - p 1 2) + (p 2 0 - p 2 1)

/-- Indicator of the selected outcome in a deterministic strategy. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_mul_le_max (a : Bool) (v : ℝ) : bit a * v ≤ max 0 v := by
  cases a <;> simp [bit]

/-- Equation (19) has the sharp local deterministic upper bound zero. -/
theorem deterministic_bound (a b : Fin 3 → Bool) :
    value (fun i => bit (a i)) (fun j => bit (b j))
      (fun i j => bit (a i) * bit (b j)) ≤ 0 := by
  have h0 := bit_mul_le_max (a 0) (bit (b 0) + bit (b 1) + bit (b 2) - 2)
  have h1 := bit_mul_le_max (a 1) (bit (b 0) + bit (b 1) - bit (b 2) - 1)
  have h2 := bit_mul_le_max (a 2) (bit (b 0) - bit (b 1))
  have hb : max 0 (bit (b 0) + bit (b 1) + bit (b 2) - 2) +
      max 0 (bit (b 0) + bit (b 1) - bit (b 2) - 1) + max 0 (bit (b 0) - bit (b 1)) ≤ bit (b 0) := by
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> norm_num [bit, hb0, hb1, hb2]
  dsimp [value]
  nlinarith only [h0, h1, h2, hb]

/-- Finite shared randomness preserves the local upper bound. -/
theorem local_mixture_bound {K : Type*} [Fintype K] (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a b : K → Fin 3 → Bool) :
    (∑ k, w k * value (fun i => bit (a k i)) (fun j => bit (b k j))
      (fun i j => bit (a k i) * bit (b k j))) ≤ 0 :=
  Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (deterministic_bound (a k) (b k))

/-- A real planar Bloch effect for the selected binary outcome. -/
noncomputable def spinEffect (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + z) / 2 : ℝ), (x / 2 : ℝ); (x / 2 : ℝ), ((1 - z) / 2 : ℝ)]

/-- The joint singlet probability in the physical planar model. -/
theorem singlet_joint (x z y w : ℝ) :
    (singletProjector * (spinEffect x z ⊗ₖ spinEffect y w)).trace.re =
      (1 - x * y - z * w) / 4 := by
  norm_num [spinEffect, singletProjector, singletAmplitude, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
    Qatlib.Foundations.PPTMatrix.OperatorCones.pureState, Matrix.vecMulVec_apply, Prod.mk.injEq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, smul_eq_mul]
  ring

/-- The source's planar directions at 0, π/3 and 2π/3. -/
noncomputable def aliceDirections : Fin 3 → ℝ × ℝ :=
  ![(0,1), (Real.sqrt 3 / 2, 1 / 2), (Real.sqrt 3 / 2, -1 / 2)]

/-- The source's planar directions at 4π/3, π and 2π/3. -/
noncomputable def bobDirections : Fin 3 → ℝ × ℝ :=
  ![(-Real.sqrt 3 / 2, -1 / 2), (0,-1), (Real.sqrt 3 / 2, -1 / 2)]

/-- The stated singlet and planar directions realize score 1/4
with the uniform singlet marginal probabilities. -/
theorem singlet_source_violation :
    value (fun _ => 1 / 2) (fun _ => 1 / 2)
      (fun i j => (singletProjector * (spinEffect (aliceDirections i).1 (aliceDirections i).2 ⊗ₖ
        spinEffect (bobDirections j).1 (bobDirections j).2)).trace.re) = 1 / 4 := by
  simp only [singlet_joint, value]
  norm_num [aliceDirections, bobDirections]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end QatlibQuantumEntanglement.Papers.CollinsGisin03
