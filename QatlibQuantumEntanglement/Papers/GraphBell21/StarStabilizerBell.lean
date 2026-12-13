module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Star graph stabilizers and its Bell operator

The stabilizer actions and the star graph Bell expression of arXiv:2101.10307v2,
§II, Eqs. (1) and (4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GraphBell21

variable {L : Type*} [Fintype L]

/-- Pauli Z phase on a computational basis value. -/
def phase (b : Bool) : ℂ := if b then -1 else 1

/-- The product of the local Pauli Z phases over the leaves. -/
def leafPhase (s : L → Bool) : ℂ := ∏ i, phase (s i)

private theorem phase_mul_self (b : Bool) : phase b * phase b = 1 := by
  cases b <;> simp [phase]

private theorem leafPhase_mul_self (s : L → Bool) : leafPhase s * leafPhase s = 1 := by
  simp [leafPhase, ← Finset.prod_mul_distrib, phase_mul_self]

/-- A flip on one leaf bit in the computational basis. -/
def flipLeaf [DecidableEq L] (i : L) (s : L → Bool) : L → Bool :=
  Function.update s i (!s i)

private theorem leafPhase_flip [DecidableEq L] (i : L) (s : L → Bool) :
    leafPhase (flipLeaf i s) = -leafPhase s := by
  unfold leafPhase
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (f := fun j => phase (s j)) (Finset.mem_univ i)]
  have h : (∏ j ∈ (Finset.univ \ {i}), phase (flipLeaf i s j)) =
      ∏ j ∈ (Finset.univ \ {i}), phase (s j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [flipLeaf, Function.update_of_ne hji]
  rw [h]
  simp only [flipLeaf, Function.update_self]
  cases s i <;> simp [phase]

/-- Computational-basis amplitudes of a star graph, up to a common
normalization. CZ phases occur on edges from the center to the leaves. -/
def starKet (c : ℂ) (b : Bool × (L → Bool)) : ℂ :=
  c * if b.1 then leafPhase b.2 else 1

/-- The center stabilizer acts by flipping the center with the leaf
phase, which represents X at the center and Z at every leaf. -/
def centerAction (ψ : Bool × (L → Bool) → ℂ) (b : Bool × (L → Bool)) : ℂ :=
  leafPhase b.2 * ψ (!b.1, b.2)

/-- A leaf stabilizer flips only the leaf bit and multiplies by the
Pauli Z phase at the center. -/
def leafAction [DecidableEq L] (i : L) (ψ : Bool × (L → Bool) → ℂ)
    (b : Bool × (L → Bool)) : ℂ :=
  phase b.1 * ψ (b.1, flipLeaf i b.2)

/-- The constructed star ket is a positive-one eigenvector of the center stabilizer. -/
theorem center_fixes_starKet (c : ℂ) (b : Bool × (L → Bool)) :
    centerAction (starKet c) b = starKet c b := by
  rcases b with ⟨b, s⟩
  cases b
  · simp only [centerAction, starKet, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, mul_one]
    rw [mul_left_comm, leafPhase_mul_self, mul_one]
  · simp only [centerAction, starKet, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, mul_one]
    exact mul_comm _ _

/-- Every leaf stabilizer also fixes the same star ket. -/
theorem leaf_fixes_starKet [DecidableEq L] (i : L) (c : ℂ) (b : Bool × (L → Bool)) :
    leafAction i (starKet c) b = starKet c b := by
  rcases b with ⟨b, s⟩
  cases b <;> simp [leafAction, starKet, phase, leafPhase_flip]

/-- The weighted star graph Bell operator in Eq. (4). -/
noncomputable def bellAction [DecidableEq L] (ψ : Bool × (L → Bool) → ℂ)
    (b : Bool × (L → Bool)) : ℂ :=
  (Real.sqrt 2 : ℂ) * (Fintype.card L * centerAction ψ b + ∑ i, leafAction i ψ b)

/-- The star graph amplitude vector has the exact eigenvalue
2√2 times the number of leaves for the source Bell operator. -/
theorem bellAction_starKet [DecidableEq L] (c : ℂ) (b : Bool × (L → Bool)) :
    bellAction (starKet c) b = (2 * (Real.sqrt 2 : ℂ) * Fintype.card L) * starKet c b := by
  simp only [bellAction, center_fixes_starKet, leaf_fixes_starKet, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The two vertices touched by a path controlled-Z gate. -/
def pathSupport {n : ℕ} (i : Fin n) : Finset (Fin (n + 1)) := {i.castSucc, i.succ}

/-- Distinct path edges of the same index parity are disjoint, so
all their controlled-Z gates can occupy one parallel layer. -/
theorem pathSupport_disjoint_parity {n : ℕ} (i j : Fin n)
    (hne : i ≠ j) (hparity : i.val % 2 = j.val % 2) :
    Disjoint (pathSupport i) (pathSupport j) := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [pathSupport, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    have hidx := congrArg Fin.val (hx.symm.trans hy) <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at hidx <;>
    omega

/-- The amplitude factor for a controlled-Z gate on a path edge. -/
def pathEdgePhase {n : ℕ} (s : Fin (n + 1) → Bool) (i : Fin n) : ℂ :=
  phase (s i.castSucc && s i.succ)

/-- Applying all path controlled-Z gates is the product of the two
disjoint edge layers used in the source's preparation circuit. -/
theorem pathPhase_two_layers {n : ℕ} (s : Fin (n + 1) → Bool) :
    (∏ i : Fin n, pathEdgePhase s i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0), pathEdgePhase s i) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val % 2 = 0), pathEdgePhase s i :=
  (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.val % 2 = 0) _).symm

end QatlibQuantumEntanglement.Papers.GraphBell21
