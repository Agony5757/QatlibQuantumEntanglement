module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp

/-!
# Parent POVMs and finite local hidden-variable models

The compatibility implication and Born normalization in arXiv:1510.06722v3,
Eqs. (1)–(2) and the discussion of a joint measurement.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.IncompatLhv15

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder Kronecker

variable {A B L X Y U V : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype V]
  [DecidableEq A] [DecidableEq B]

/-- The real Born pairing used for bipartite effect statistics. -/
noncomputable def born (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix A A ℂ) (F : Matrix B B ℂ) : ℝ := (ρ * (E ⊗ₖ F)).trace.re

omit [DecidableEq A] [DecidableEq B] in
private theorem born_nonneg {ρ : Matrix (A × B) (A × B) ℂ} {E : Matrix A A ℂ} {F : Matrix B B ℂ}
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) (hF : F.PosSemidef) : 0 ≤ born ρ E F :=
  (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ (hE.kronecker hF))).1

omit [DecidableEq A] [DecidableEq B] in
private theorem born_sum_left {I : Type*} (s : Finset I) (ρ : Matrix (A × B) (A × B) ℂ)
    (E : I → Matrix A A ℂ) (F : Matrix B B ℂ) :
    born ρ (∑ i ∈ s, E i) F = ∑ i ∈ s, born ρ (E i) F := by
  have h : (∑ i ∈ s, E i) ⊗ₖ F = ∑ i ∈ s, E i ⊗ₖ F := by
    ext x y
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  unfold born
  rw [h, Matrix.mul_sum, Matrix.trace_sum]
  exact map_sum Complex.reAddGroupHom _ _

omit [DecidableEq A] [DecidableEq B] in
private theorem born_sum_right {I : Type*} (s : Finset I) (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix A A ℂ) (F : I → Matrix B B ℂ) :
    born ρ E (∑ i ∈ s, F i) = ∑ i ∈ s, born ρ E (F i) := by
  have h : E ⊗ₖ (∑ i ∈ s, F i) = ∑ i ∈ s, E ⊗ₖ F i := by
    ext x y
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  unfold born
  rw [h, Matrix.mul_sum, Matrix.trace_sum]
  exact map_sum Complex.reAddGroupHom _ _

/-- Coarse-grain a parent quantum measurement using a deterministic
readout for the requested setting. -/
def marginal [DecidableEq U] (G : L → Matrix A A ℂ) (readout : X → L → U)
    (x : X) (a : U) : Matrix A A ℂ :=
  ∑ l, if readout x l = a then G l else 0

/-- Every finite parent POVM gives a normalized local model for any
state and any finite Bob POVM family. In the zero-weight branch Bob may
use a fixed valid outcome. -/
theorem local_of_parent [DecidableEq U] [DecidableEq V] (fallback : V)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (G : L → Matrix A A ℂ) (hG : ∀ l, (G l).PosSemidef) (hGt : ∑ l, G l = 1)
    (F : Y → V → Matrix B B ℂ) (hF : ∀ y b, (F y b).PosSemidef) (hFt : ∀ y, ∑ b, F y b = 1)
    (readout : X → L → U) :
    ∃ w : L → ℝ, ∃ response : L → Y → V → ℝ,
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      (∀ l y b, 0 ≤ response l y b) ∧ (∀ l y, ∑ b, response l y b = 1) ∧
      ∀ x y a b, born ρ (marginal G readout x a) (F y b) =
        ∑ l, w l * ((if readout x l = a then 1 else 0) * response l y b) := by
  let w : L → ℝ := fun l => born ρ (G l) 1
  let response : L → Y → V → ℝ := fun l y b =>
    if w l = 0 then (if b = fallback then 1 else 0) else born ρ (G l) (F y b) / w l
  have hw : ∀ l, 0 ≤ w l := fun l => born_nonneg hρ (hG l) Matrix.PosSemidef.one
  have hmass : (∑ l, w l) = 1 := by
    change (∑ l, born ρ (G l) 1) = 1
    rw [← born_sum_left, hGt, born, one_kronecker_one, mul_one, ht, Complex.one_re]
  have hrow : ∀ l y, (∑ b, born ρ (G l) (F y b)) = w l := by
    intro l y
    rw [← born_sum_right, hFt]
  have hfactor : ∀ l y b, w l * response l y b = born ρ (G l) (F y b) := by
    intro l y b
    by_cases hz : w l = 0
    · have hle : born ρ (G l) (F y b) ≤ w l := by
        rw [← hrow l y]
        exact Finset.single_le_sum (fun c _ => born_nonneg hρ (hG l) (hF y c)) (Finset.mem_univ b)
      have hzero := le_antisymm (hle.trans_eq hz) (born_nonneg hρ (hG l) (hF y b))
      rw [hz, zero_mul, hzero]
    · simp only [response, ite_eq_right hz]
      exact mul_div_cancel₀ _ hz
  refine ⟨w, response, hw, hmass, ?_, ?_, ?_⟩
  · intro l y b
    by_cases hz : w l = 0
    · simp only [response, ite_eq_left hz]
      split <;> positivity
    · simpa [response, hz] using div_nonneg (born_nonneg hρ (hG l) (hF y b)) (hw l)
  · intro l y
    by_cases hz : w l = 0
    · simp [response, hz]
    · simp only [response, ite_eq_right hz, ← Finset.sum_div, hrow, div_self hz]
  · intro x y a b
    rw [marginal, born_sum_left]
    apply Finset.sum_congr rfl
    intro l _
    by_cases ha : readout x l = a
    · simp [ha, hfactor]
    · simp [ha, born]

/-- The reduced state on Bob obtained by tracing out Alice. -/
def bobState (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b c => ∑ a, ρ (a, b) (a, c)

omit [DecidableEq B] in
private theorem trace_one_left (ρ : Matrix (A × B) (A × B) ℂ) (F : Matrix B B ℂ) :
    (ρ * ((1 : Matrix A A ℂ) ⊗ₖ F)).trace = (bobState ρ * F).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, if c = a then ρ (a,b) (c,d) * F d b else 0) =
        ∑ a, ∑ b, ∑ d, ∑ c, if c = a then ρ (a,b) (c,d) * F d b else 0 := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ρ (a,b) (a,d) * F d b := by simp
    _ = ∑ b, ∑ d, ∑ a, ρ (a,b) (a,d) * F d b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := by simp only [bobState, Finset.sum_mul]

omit [DecidableEq B] in
/-- Moving the unbiased noise from Alice's effect into the bipartite
state preserves the Born table. For trace-one qubit effects and
t = 1/2 this is the identity of Eqs. (7)–(8). -/
theorem born_noisy_left_eq (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix A A ℂ) (F : Matrix B B ℂ) (η t : ℂ) (he : E.trace = 1) :
    born ρ (η • E + ((1 - η) * t) • 1) F =
      born (η • ρ + ((1 - η) * t) • ((1 : Matrix A A ℂ) ⊗ₖ bobState ρ)) E F := by
  simp only [born, add_kronecker, smul_kronecker, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [trace_one_left, ← mul_kronecker_mul, one_mul, trace_kronecker, he, one_mul]

end QatlibQuantumEntanglement.Papers.IncompatLhv15
