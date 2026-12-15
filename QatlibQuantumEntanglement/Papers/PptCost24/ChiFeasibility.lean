module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.Linarith

/-!
# Exact finite chi hierarchy on PPT states

Lami, Mele and Regula, arXiv:2405.09613v2, Eqs. (5)–(6). The trace
of a final feasible operator is at least the input trace. For PPT
inputs the minimum at every level is attained by alternating the
operator and its partial transpose.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptCost24

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder MatrixOrder

variable {A B : Type*}

local notation "Op" => Matrix (A × B) (A × B) ℂ

/-- A terminal matrix is feasible for the level-`p` chi problem if
there is a chain of operators with exactly the bounds of Eq. (6). -/
def ChiFeasible (ρ : Op) : ℕ → Op → Prop
  | 0, S => -S ≤ partialTransposeRef ρ ∧ partialTransposeRef ρ ≤ S
  | p + 1, S => ∃ T, ChiFeasible ρ p T ∧ -S ≤ partialTransposeRef T ∧ partialTransposeRef T ≤ S

private theorem partialTranspose_involutive (X : Op) :
    partialTransposeRef (partialTransposeRef X) = X := rfl

private theorem trace_partialTranspose [Fintype A] [Fintype B] (X : Op) :
    (partialTransposeRef X).trace = X.trace := rfl

private theorem trace_re_mono [Fintype A] [Fintype B] {X Y : Op} (h : X ≤ Y) :
    X.trace.re ≤ Y.trace.re := by
  have ht := (Complex.le_def.mp ((Matrix.le_iff.mp h).trace_nonneg)).1
  simp only [Complex.zero_re, Matrix.trace_sub, Complex.sub_re] at ht
  exact sub_nonneg.mp ht

/-- The feasible terminal trace is bounded below by the input trace at
every level. The intermediate traces provide the same lower bound. -/
theorem trace_le_of_chiFeasible [Fintype A] [Fintype B] {ρ S : Op} {p : ℕ}
    (h : ChiFeasible ρ p S) : ρ.trace.re ≤ S.trace.re := by
  induction p generalizing S with
  | zero =>
    simpa only [trace_partialTranspose] using trace_re_mono h.2
  | succ p ih =>
    obtain ⟨T, hT, _, hTS⟩ := h
    have hstep : T.trace.re ≤ S.trace.re := by
      simpa only [trace_partialTranspose] using trace_re_mono hTS
    exact (ih hT).trans hstep

private def chiCandidate (ρ : Op) : ℕ → Op
  | 0 => partialTransposeRef ρ
  | p + 1 => partialTransposeRef (chiCandidate ρ p)

private theorem chiCandidate_pos {ρ : Op} (hρ : ρ.PosSemidef)
    (hppt : (partialTransposeRef ρ).PosSemidef) (p : ℕ) :
    (chiCandidate ρ p).PosSemidef ∧ (partialTransposeRef (chiCandidate ρ p)).PosSemidef := by
  induction p with
  | zero => exact ⟨hppt, by rwa [chiCandidate, partialTranspose_involutive]⟩
  | succ p ih =>
    refine ⟨ih.2, ?_⟩
    rw [chiCandidate, partialTranspose_involutive]
    exact ih.1

private theorem neg_le_self_of_posSemidef {X : Op} (h : X.PosSemidef) : -X ≤ X :=
  (neg_nonpos.mpr h.nonneg).trans h.nonneg

private theorem chiCandidate_feasible {ρ : Op} (hρ : ρ.PosSemidef)
    (hppt : (partialTransposeRef ρ).PosSemidef) (p : ℕ) :
    ChiFeasible ρ p (chiCandidate ρ p) := by
  induction p with
  | zero => exact ⟨neg_le_self_of_posSemidef hppt, le_rfl⟩
  | succ p ih => exact ⟨chiCandidate ρ p, ih,
      neg_le_self_of_posSemidef (chiCandidate_pos hρ hppt p).2, le_rfl⟩

private theorem trace_chiCandidate [Fintype A] [Fintype B] (ρ : Op) (p : ℕ) :
    (chiCandidate ρ p).trace = ρ.trace := by
  induction p with
  | zero => exact trace_partialTranspose ρ
  | succ p ih => simpa only [chiCandidate, trace_partialTranspose] using ih

/-- Equation (6) has an attained minimum of one at every finite level
on any PPT density operator. -/
theorem chi_obj_isLeast_one_of_ppt [Fintype A] [Fintype B] {ρ : Op}
    (hρ : ρ.PosSemidef) (hppt : (partialTransposeRef ρ).PosSemidef)
    (htrace : ρ.trace = 1) (p : ℕ) :
    IsLeast {t : ℝ | ∃ S, ChiFeasible ρ p S ∧ S.trace.re = t} 1 := by
  refine ⟨⟨chiCandidate ρ p, chiCandidate_feasible hρ hppt p, ?_⟩, ?_⟩
  · rw [trace_chiCandidate, htrace, Complex.one_re]
  · rintro t ⟨S, hS, rfl⟩
    simpa only [htrace, Complex.one_re] using trace_le_of_chiFeasible hS

end QatlibQuantumEntanglement.Papers.PptCost24
