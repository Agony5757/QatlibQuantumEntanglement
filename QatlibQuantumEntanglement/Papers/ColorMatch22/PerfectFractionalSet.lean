module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Perfect fractional independent sets and three-color counts in the 1-2 network

ArXiv:2202.00905v2, Definition 5 (ECS networks and PFIS), §III D and Figure 6.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ColorMatch22

/-- Parties `A, B, C, D` of the four-party 1-2 network. -/
abbrev Party : Type := Fin 4

/-- Sources `ν` (bipartite: `A, D`), `λ` (tripartite: `A, B, C`) and `µ` (tripartite: `B, C, D`). -/
def sourceParties : Fin 3 → Party → Bool
  | 0, 0 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 2 => true
  | 2, 1 => true
  | 2, 2 => true
  | 2, 3 => true
  | _, _ => false

/-- Number of parties connected to a source. -/
def sourceDegree (i : Fin 3) : ℕ :=
  ∑ j, if sourceParties i j then 1 else 0

/-- Printed weights `x_A = x_D = 1/2`, `x_B = x_C = 1/4` of the 1-2 network. -/
noncomputable def oneTwoWeights : Party → ℝ := ![1 / 2, 1 / 4, 1 / 4, 1 / 2]

/-- The printed weights form a Perfect Fractional Independent Set of the 1-2 network. -/
theorem one_two_pfis :
    (∀ j, 0 < oneTwoWeights j ∧ oneTwoWeights j < 1) ∧
      ∀ i, ∑ j, (if sourceParties i j then (1 : ℝ) else 0) * oneTwoWeights j = 1 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [oneTwoWeights]
  · intro i
    fin_cases i <;>
      norm_num [sourceParties, oneTwoWeights, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Every network whose sources are all `k`-partite admits the PFIS `x_j = 1 / k`. -/
theorem regular_pfis {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (adj : I → J → Bool) (k : ℕ) (hk : k ≠ 0)
    (hreg : ∀ i, ∑ j, (if adj i j then (1 : ℕ) else 0) = k) (i : I) :
    ∑ j, (if adj i j then (1 : ℝ) else 0) * ((1 : ℝ) / k) = 1 := by
  rw [← Finset.sum_mul]
  have hs : (∑ j, (if adj i j then (1 : ℝ) else 0)) = (k : ℝ) := by
    exact_mod_cast hreg i
  rw [hs]
  field_simp

/-- The 1-2 network is an Exclusive Common-Source network: every source is the only common
source of two distinct parties. -/
theorem one_two_ecs :
    ∀ i : Fin 3, ∃ j j' : Party, j ≠ j' ∧ sourceParties i j ∧ sourceParties i j' ∧
      ∀ i' : Fin 3, i' ≠ i → ¬ (sourceParties i' j ∧ sourceParties i' j') := by
  decide

/-- The coherent uniform three-color state `(|000⟩ + |111⟩ + |222⟩) / √3` is normalized. -/
theorem three_color_state_norm : 3 * (1 / Real.sqrt 3) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Set of color triples of the three sources in which no party sees a color match:
all three colors are distinct. -/
def noMatchTriples : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- The two cyclic orientation classes of all-distinct color triples. -/
def cyclicTriples (s : Fin 3) : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun t => t.2.1 = t.1 + s ∧ t.2.2 = t.2.1 + s

/-- There are exactly six no-match color triples among the `27` equiprobable ones. -/
theorem noMatchTriples_card : noMatchTriples.card = 6 := by decide

/-- The first cyclic orientation class contains three triples. -/
theorem cyclicTriples_one_card : (cyclicTriples 1).card = 3 := by decide

/-- The second cyclic orientation class contains three triples. -/
theorem cyclicTriples_two_card : (cyclicTriples 2).card = 3 := by decide

/-- The two cyclic orientation classes partition the six no-match color triples. -/
theorem cyclic_two_partition : cyclicTriples 1 ∪ cyclicTriples 2 = noMatchTriples := by decide

/-- Probability `1 / 3²` of one cyclic class under the uniform three-color distribution. -/
theorem cyclic_probability : (3 : ℝ) / 27 = 1 / 3 ^ 2 := by norm_num

/-- Probability `2 / 9` of all no-match outcomes under the uniform three-color distribution. -/
theorem noMatch_probability : (6 : ℝ) / 27 = (2 : ℝ) / 9 := by norm_num

end QatlibQuantumEntanglement.Papers.ColorMatch22
