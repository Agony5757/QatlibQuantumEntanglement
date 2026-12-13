module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Outcome lifting and attainable nonsignaling Bell scores

Jebarathinam, Hung, Chen and Liang, arXiv:1905.09867v2,
Proposition 1, Eqs. (7)–(14).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BroadLift19

open Finset

variable {A B C X Y : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [Fintype X] [Fintype Y] [DecidableEq B] [DecidableEq C]

/-- The finite conditional table indexed by two outputs and two inputs. -/
abbrev Table (A B X Y : Type*) := A → B → X → Y → ℝ

/-- The nonsignaling probability constraints on the finite table. -/
def IsNonsignaling (p : Table A B X Y) : Prop :=
  (∀ a b x y, 0 ≤ p a b x y) ∧
  (∀ x y, (∑ a, ∑ b, p a b x y) = 1) ∧
  (∀ a x y y', (∑ b, p a b x y) = ∑ b, p a b x y') ∧
  (∀ b x x' y, (∑ a, p a b x y) = ∑ a, p a b x' y)

/-- The Bell functional with the conventional sum over inputs and outcomes. -/
noncomputable def score (coef p : Table A B X Y) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, coef a b x y * p a b x y

/-- Merge each setting's selected refined outcomes. -/
noncomputable def merge (f : Y → C → B) (p : Table A C X Y) : Table A B X Y :=
  fun a b x y => ∑ j, if f y j = b then p a j x y else 0

/-- Pull back the coefficients along the setting-dependent outcome map. -/
def liftCoefficients (f : Y → C → B) (coef : Table A B X Y) : Table A C X Y :=
  fun a j x y => coef a (f y j) x y

omit [DecidableEq C] in
private theorem sum_fibers (f : C → B) (p : C → ℝ) :
    (∑ b, ∑ j, if f j = b then p j else 0) = ∑ j, p j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

omit [Fintype X] [Fintype Y] [DecidableEq C] in
/-- Merging preserves the normalization and both nonsignaling marginals. -/
theorem merge_nonsignaling (f : Y → C → B) {p : Table A C X Y} (hp : IsNonsignaling p) :
    IsNonsignaling (merge f p) := by
  obtain ⟨nonneg, normalized, alice, bob⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y
    exact Finset.sum_nonneg fun j _ => by
      split <;> simp [nonneg]
  · intro x y
    simp only [merge, sum_fibers]
    exact normalized x y
  · intro a x y y'
    simp only [merge, sum_fibers]
    exact alice a x y y'
  · intro b x x' y
    simp only [merge]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset A))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : f y j = b
    · simpa [h] using bob j x x' y
    · simp [h]

omit [DecidableEq C] in
/-- A lifted functional equals the original score of the merged table. -/
theorem lifted_score (f : Y → C → B) (coef : Table A B X Y) (p : Table A C X Y) :
    score (liftCoefficients f coef) p = score coef (merge f p) := by
  unfold score
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  simp only [merge, Finset.mul_sum, ← Finset.sum_comm (s := (univ : Finset C))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [liftCoefficients]
  simp_rw [mul_ite, mul_zero]
  simp

omit [Fintype A] [Fintype X] [Fintype Y] in
/-- Merging successively along maps agrees with merging along their composite. -/
theorem merge_section (f : Y → C → B) (g : Y → B → C)
    (hf : ∀ y b, f y (g y b) = b) (p : Table A B X Y) :
    merge f (merge g p) = p := by
  funext a b x y
  simp only [merge]
  have h (j : C) :
      (if f y j = b then ∑ i, if g y i = j then p a i x y else 0 else 0) =
        ∑ i, if g y i = j then (if f y j = b then p a i x y else 0) else 0 := by
    by_cases h : f y j = b
    · simp [h]
    · simp [h]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [hf]

/-- Outcome lifting preserves the entire finite nonsignaling score set.
A setting-wise section reinserts zero-probability outcomes. -/
theorem attainable_score_iff (f : Y → C → B) (g : Y → B → C)
    (hf : ∀ y b, f y (g y b) = b) (coef : Table A B X Y) (t : ℝ) :
    (∃ p : Table A C X Y, IsNonsignaling p ∧ score (liftCoefficients f coef) p = t) ↔
    (∃ p : Table A B X Y, IsNonsignaling p ∧ score coef p = t) := by
  constructor
  · rintro ⟨p,hp,ht⟩
    exact ⟨merge f p, merge_nonsignaling f hp, (lifted_score f coef p).symm.trans ht⟩
  · rintro ⟨p,hp,ht⟩
    refine ⟨merge g p, merge_nonsignaling g hp, ?_⟩
    rw [lifted_score, merge_section f g hf, ht]

end QatlibQuantumEntanglement.Papers.BroadLift19
