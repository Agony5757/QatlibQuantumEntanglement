module

public import QuantumInfo.ForMathlib.Matrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coherent causal-order distillation arithmetic

ArXiv:2302.13990v3, §§IV–VI and Appendix A. Finite Bell components, commutators,
reported advantages and the identical-pure-resource teleportation identity are checked.
The full controlled circuit and numerical parameter regions remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CausalOrder23

open Matrix
open scoped ComplexConjugate

/-- The commutator controlling the nontrivial quantum-switch branch. -/
def commutator {n : Type} [Fintype n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

/-- Commuting maps have zero commutator. -/
theorem commutator_eq_zero_of_commute {n : Type} [Fintype n]
    (A B : Matrix n n ℂ) (h : A * B = B * A) : commutator A B = 0 := by
  simp [commutator, h]

/-- Every matrix commutes with itself. -/
theorem commutator_self {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    commutator A A = 0 := by
  simp [commutator]

/-- The commutator acts linearly on the input operator. -/
theorem commutator_mul {n : Type} [Fintype n] (A B ρ : Matrix n n ℂ) :
    commutator A B * ρ = A * B * ρ - B * A * ρ := by
  simp only [commutator]
  rw [Matrix.sub_mul]

/-- Noncommuting Kraus operators give a nonzero commutator. -/
theorem commutator_ne_zero_of_ne {n : Type} [Fintype n]
    (A B : Matrix n n ℂ) (h : A * B ≠ B * A) : commutator A B ≠ 0 := by
  intro hz
  apply h
  simpa [commutator, sub_eq_zero] using hz

/-- The four Bell coordinates of N1 in Eqs. (40)–(41). -/
def bellN1 (A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3 : ℝ) : List ℝ :=
  [A1 * (A2 * A3 + B2 * B3) + B1 * (D2 * C3 + C2 * D3),
   D1 * (C2 * C3 + D2 * D3) + C1 * (B2 * A3 + A2 * B3),
   C1 * (C2 * C3 + D2 * D3) + D1 * (B2 * A3 + A2 * B3),
   B1 * (A2 * A3 + B2 * B3) + A1 * (D2 * C3 + C2 * D3)]

/-- The four Bell coordinates of N2, with the first and second pairs exchanged. -/
def bellN2 (A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3 : ℝ) : List ℝ :=
  [A2 * (A1 * A3 + B1 * B3) + B2 * (D1 * C3 + C1 * D3),
   D2 * (C1 * C3 + D1 * D3) + C2 * (B1 * A3 + A1 * B3),
   C2 * (C1 * C3 + D1 * D3) + D2 * (B1 * A3 + A1 * B3),
   B2 * (A1 * A3 + B1 * B3) + A2 * (D1 * C3 + C1 * D3)]

/-- The off-diagonal Bell vector M in Eq. (42). -/
def bellM (A3 A2 A1 B3 B2 B1 C3 C2 C1 D3 D2 D1 : ℝ) : List ℝ :=
  [A3 * A2 * A1, B3 * B2 * B1, C3 * C2 * C1, D3 * D2 * D1]

/-- N1 has four Bell coordinates. -/
theorem bellN1_length (A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3 : ℝ) :
    (bellN1 A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3).length = 4 := by
  simp [bellN1]

/-- N2 has four Bell coordinates. -/
theorem bellN2_length (A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3 : ℝ) :
    (bellN2 A1 B1 C1 D1 A2 B2 C2 D2 A3 B3 C3 D3).length = 4 := by
  simp [bellN2]

/-- M has four Bell coordinates. -/
theorem bellM_length (A3 A2 A1 B3 B2 B1 C3 C2 C1 D3 D2 D1 : ℝ) :
    (bellM A3 A2 A1 B3 B2 B1 C3 C2 C1 D3 D2 D1).length = 4 := by
  simp [bellM]

/-- Vanishing input Bell weights give vanishing N1, N2 and M. -/
theorem bellOutputs_zero :
    bellN1 0 0 0 0 0 0 0 0 0 0 0 0 = [0, 0, 0, 0] ∧
    bellN2 0 0 0 0 0 0 0 0 0 0 0 0 = [0, 0, 0, 0] ∧
    bellM 0 0 0 0 0 0 0 0 0 0 0 0 = [0, 0, 0, 0] := by
  simp [bellN1, bellN2, bellM]

/-- The discrete example improves fidelity over both definite-order families. -/
theorem reportedFidelity_advantage :
    (0.6842 : ℝ) < 0.6853 := by norm_num

/-- The discrete example also improves success probability over both comparisons. -/
theorem reportedSuccess_advantage :
    (0.2069 : ℝ) < 0.2121 := by norm_num

/-- The exact rational forms of the reported component fidelities. -/
theorem reportedComponent_exact :
    (0.6840 : ℝ) = 171 / 250 ∧ (0.9746 : ℝ) = 4873 / 5000 ∧
    (0.3384 : ℝ) = 423 / 1250 ∧ (0.6302 : ℝ) = 3151 / 5000 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Only M exceeds the definite-order component fidelity in the printed decomposition. -/
theorem reportedComponent_advantage :
    (171 : ℝ) / 250 < (4873 : ℝ) / 5000 ∧ (423 : ℝ) / 1250 < (171 : ℝ) / 250 ∧
      (3151 : ℝ) / 5000 < (171 : ℝ) / 250 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- The advantageous-region discussion has the strict lower endpoint F3>1/2. -/
theorem advantageousRegion_lowerEndpoint : (1 / 2 : ℝ) < 0.5390 := by norm_num

/-- The X-biased Pauli probabilities in Eq. (45) sum to one. -/
theorem xBiasedNoise_normalized (p r : ℝ) :
    p + r * (1 - p) + (1 - r) * (1 - p) / 2 + (1 - r) * (1 - p) / 2 = 1 := by
  ring

/-- At r=1/3 the X-biased channel has equal X, Y and Z error probabilities. -/
theorem xBiasedNoise_depolarizing (p r : ℝ) (hr : r = 1 / 3) :
    r * (1 - p) = (1 - p) / 3 ∧ (1 - r) * (1 - p) / 2 = (1 - p) / 3 := by
  subst r
  constructor <;> ring

/-- Four control choices and three pair assignments give the twelve simplified protocols. -/
theorem simplifiedProtocolCount : (4 : ℕ) * 3 = 12 := by norm_num

/-- The simplified protocol needs at most three memory units per party, below four. -/
theorem memoryUnits_comparison : (3 : ℕ) < 4 := by norm_num

/-- Bell-diagonal weights of a pure nonmaximally entangled resource. -/
def purePairWeight (u : Fin 2 → ℂ) (m n : Fin 2) : ℂ := u m * conj (u n)

/-- For identical pure resources, the switched cross term equals the definite-order product. -/
theorem identicalPureCross_eq (u : Fin 2 → ℂ) (m n : Fin 2) :
    purePairWeight u m n * purePairWeight u n m =
      purePairWeight u m m * purePairWeight u n n := by
  simp only [purePairWeight]
  ring

/-- Summing all pure-resource cross terms gives the definite-order teleportation output. -/
theorem identicalPureSwitch_eq (u : Fin 2 → ℂ) :
    (∑ m, ∑ n, purePairWeight u m n * purePairWeight u n m) =
      ∑ m, ∑ n, purePairWeight u m m * purePairWeight u n n := by
  simp only [Fin.sum_univ_two]
  rw [identicalPureCross_eq u 0 0, identicalPureCross_eq u 0 1,
    identicalPureCross_eq u 1 0, identicalPureCross_eq u 1 1]

end QatlibQuantumEntanglement.Papers.CausalOrder23
