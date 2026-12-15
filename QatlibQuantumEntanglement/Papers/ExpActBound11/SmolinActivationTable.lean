module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smolin-state activation BSM table and normalization erratum

ArXiv:1111.6170v1, Eqs. (1)–(3), Table I, and p. 3 four-qubit witness `W = I⊗4 - X⊗4 - Y⊗4 - Z⊗4`:
- Every one of the 16 simultaneous BSM outcomes `(BB', CC')` in Table I projects
  `|φ_i⟩_{BC} ⊗ |ψ⁺⟩_{B'C'}` onto a unique Bell state `|φ_i⟩_{AD}` with squared amplitude `1/4`,
  matching Table I entry-for-entry.
- The normalized Smolin state `ρ_s = (1/4) ∑ |φ_i⟩⟨φ_i|_{AD} ⊗ |φ_i⟩⟨φ_i|_{BC}` has trace `1` and
  witness expectation `Tr(W ρ_s) = -2`, whereas the unnormalized sum printed in Eqs. (1) and (3)
  (missing the `1/4` factor) has trace `4 ≠ 1` and witness value `-8 ≠ -2`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpActBound11

/-- Bell-state labels: `0 = |φ⁺⟩`, `1 = |φ⁻⟩`, `2 = |ψ⁺⟩`, `3 = |ψ⁻⟩`. -/
abbrev BellIdx : Type := Fin 4

/-- Integer Bell amplitude matrix `√2 · M_i[b, c]` in the computational basis. -/
def bellMatInt : BellIdx → Fin 2 → Fin 2 → ℤ
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 0 => 1
  | 1, 1, 1 => -1
  | 2, 0, 1 => 1
  | 2, 1, 0 => 1
  | 3, 0, 1 => 1
  | 3, 1, 0 => -1
  | _, _, _ => 0

/-- Real Bell amplitude matrix `√2 · M_i[b, c]`. -/
def bellMat (i : BellIdx) (b c : Fin 2) : ℝ :=
  (bellMatInt i b c : ℝ)

/-- Integer contraction sum `4 · ⟨a|_{BB'} ⟨b|_{CC'} (|φ_i⟩_{BC} ⊗ |ψ⁺⟩_{B'C'})`. -/
def bsmInt (a b i : BellIdx) : ℤ :=
  ∑ qB : Fin 2, ∑ qC : Fin 2, ∑ qBp : Fin 2, ∑ qCp : Fin 2,
    bellMatInt i qB qC * bellMatInt 2 qBp qCp * bellMatInt a qB qBp * bellMatInt b qC qCp

/-- Exact BSM contraction amplitude `⟨a|_{BB'} ⟨b|_{CC'} (|φ_i⟩_{BC} ⊗ |ψ⁺⟩_{B'C'})`. -/
noncomputable def bsmAmplitude (a b i : BellIdx) : ℝ :=
  (1 / 4 : ℝ) * (bsmInt a b i : ℝ)

/-- Printed Table I mapping `(CC', BB') ↦ AD` (row `b = CC'`, column `a = BB'`). -/
def tableI (b a : BellIdx) : BellIdx :=
  match b, a with
  | 0, 0 => 2
  | 0, 1 => 3
  | 0, 2 => 0
  | 0, 3 => 1
  | 1, 0 => 3
  | 1, 1 => 2
  | 1, 2 => 1
  | 1, 3 => 0
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 3
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 3
  | 3, 3 => 2

/-- Every one of the four Bell states is normalized (`∑ (M_i / √2)² = 1`). -/
theorem bell_norm (i : BellIdx) :
    (1 / 2 : ℝ) * ∑ b : Fin 2, ∑ c : Fin 2, (bellMat i b c) ^ 2 = 1 := by
  have hint : ∀ j : BellIdx,
      ∑ b : Fin 2, ∑ c : Fin 2, (bellMatInt j b c) ^ 2 = 2 := by decide
  have hcast : (∑ b : Fin 2, ∑ c : Fin 2, (bellMat i b c) ^ 2) = (2 : ℝ) := by
    simpa [bellMat] using congrArg (Int.cast (R := ℝ)) (hint i)
  rw [hcast]
  norm_num

/-- Integer Table I contraction identity: `(4 · amp)² = 4` iff `i = tableI b a`, else `0`. -/
theorem bsmInt_sq_tableI :
    ∀ a b i : BellIdx, (bsmInt a b i) ^ 2 = if i = tableI b a then 4 else 0 := by
  decide

/-- Table I exact verification: for every pair of BSM outcomes `(a, b)` on `(BB', CC')` and every
Bell index `i`, the squared contraction probability equals `1/4` when `i = tableI b a` and `0`
otherwise. -/
theorem tableI_exact (a b i : BellIdx) :
    (bsmAmplitude a b i) ^ 2 = if i = tableI b a then (1 / 4 : ℝ) else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (bsmInt_sq_tableI a b i)
  unfold bsmAmplitude
  rw [mul_pow]
  by_cases hi : i = tableI b a
  · simp only [hi, ↓reduceIte] at h ⊢
    push_cast at h
    rw [h]
    norm_num
  · simp only [hi, ↓reduceIte] at h ⊢
    push_cast at h
    rw [h]
    norm_num

/-- Eigenvalue signs of `X⊗2, Y⊗2, Z⊗2` on the four Bell states. -/
def pauliEigenSign : Fin 3 → BellIdx → ℝ
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => 1
  | 0, 3 => -1
  | 1, 0 => -1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => -1
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => -1
  | 2, 3 => -1

/-- Witness expectation `1 - (λ_X² + λ_Y² + λ_Z²) = -2` on every paired Bell component
`|φ_i⟩⟨φ_i|_{AD} ⊗ |φ_i⟩⟨φ_i|_{BC}`. -/
theorem smolin_component_witness (i : BellIdx) :
    1 - ((pauliEigenSign 0 i) ^ 2 + (pauliEigenSign 1 i) ^ 2 + (pauliEigenSign 2 i) ^ 2) = -2 := by
  fin_cases i <;> simp [pauliEigenSign] <;> norm_num

/-- Normalized Smolin state `ρ_s = (1/4) ∑_{i=0}^3 |φ_i⟩⟨φ_i| ⊗ |φ_i⟩⟨φ_i|` has unit trace `1`
and witness value `-2` (matching p. 3), whereas the unnormalized sum printed in Eqs. (1) and (3)
without the `1/4` prefactor has trace `4 ≠ 1` and witness value `-8 ≠ -2`. -/
theorem printed_eq1_eq3_missing_quarter :
    (∑ _i : BellIdx, (1 / 4 : ℝ)) = 1 ∧
      (∑ i : BellIdx, (1 / 4 : ℝ) *
        (1 - ((pauliEigenSign 0 i) ^ 2 + (pauliEigenSign 1 i) ^ 2 + (pauliEigenSign 2 i) ^ 2))) = -2 ∧
      (∑ _i : BellIdx, (1 : ℝ)) = 4 ∧
      (∑ _i : BellIdx, (1 : ℝ)) ≠ 1 ∧
      (∑ i : BellIdx,
        (1 - ((pauliEigenSign 0 i) ^ 2 + (pauliEigenSign 1 i) ^ 2 + (pauliEigenSign 2 i) ^ 2))) = -8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [smolin_component_witness]
  · simp
  · simp
  · simp [smolin_component_witness]; norm_num

end QatlibQuantumEntanglement.Papers.ExpActBound11
