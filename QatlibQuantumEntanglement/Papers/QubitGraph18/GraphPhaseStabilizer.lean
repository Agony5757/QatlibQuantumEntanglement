module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computational phases and graph-state stabilizers

ArXiv:1812.10428v1, §II A, Eq. (4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QubitGraph18

variable {V E : Type*} [DecidableEq V]

/-- The sign contributed by a bit to a Pauli Z eigenvalue. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- Acting by Pauli X at the specified vertex flips its bit. -/
def flip (v : V) (b : V → Bool) (u : V) : Bool :=
  if u = v then !b u else b u

/-- The computational phase of the controlled-Z edge circuit. -/
def phase (edges : Finset E) (source target : E → V) (b : V → Bool) : ℤ :=
  ∏ e ∈ edges, sign (b (source e) && b (target e))

/-- Each incident edge contributes the Z phase of its other endpoint.
A simple graph with each undirected edge listed once gives Eq. (4). -/
def incidentPhase (edges : Finset E) (source target : E → V) (v : V) (b : V → Bool) : ℤ :=
  ∏ e ∈ edges, if source e = v then sign (b (target e))
    else if target e = v then sign (b (source e)) else 1

private theorem edge_flip (s t v : V) (h : s ≠ t) (b : V → Bool) :
    sign (flip v b s && flip v b t) =
      (if s = v then sign (b t) else if t = v then sign (b s) else 1) *
        sign (b s && b t) := by
  by_cases hs : s = v
  · subst v
    have ht : t ≠ s := Ne.symm h
    cases bs : b s <;> cases bt : b t <;> norm_num [sign, flip, bs, bt, ht]
  · by_cases ht : t = v
    · subst v
      cases bs : b s <;> cases bt : b t <;> norm_num [sign, flip, bs, bt, hs]
    · simp [flip, hs, ht]

/-- A phase change under a single bit flip equals the adjacent Z signs. -/
theorem phase_flip (edges : Finset E) (source target : E → V)
    (h : ∀ e ∈ edges, source e ≠ target e) (v : V) (b : V → Bool) :
    phase edges source target (flip v b) =
      incidentPhase edges source target v b * phase edges source target b := by
  rw [phase, incidentPhase, phase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e he
  exact edge_flip _ _ v (h e he) b

/-- The coefficient action of X at a vertex and Z at its neighbors
fixes every amplitude of the graph state, with an arbitrary common scale. -/
theorem stabilizer_fixes_amplitudes (edges : Finset E) (source target : E → V)
    (h : ∀ e ∈ edges, source e ≠ target e) (v : V) (b : V → Bool) (a : ℂ) :
    (incidentPhase edges source target v b : ℂ) *
      (a * (phase edges source target (flip v b) : ℂ)) =
        a * (phase edges source target b : ℂ) := by
  have hs : incidentPhase edges source target v b * incidentPhase edges source target v b = 1 := by
    rw [incidentPhase, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro e _
    split_ifs <;> first | rfl | simp only [sign]; split <;> norm_num
  have hs' : (incidentPhase edges source target v b : ℂ) *
      (incidentPhase edges source target v b : ℂ) = 1 := by exact_mod_cast hs
  rw [phase_flip edges source target h v b, Int.cast_mul]
  calc
    _ = a * (((incidentPhase edges source target v b : ℂ) *
      (incidentPhase edges source target v b : ℂ)) * (phase edges source target b : ℂ)) := by
      ring
    _ = _ := by rw [hs', one_mul]

end QatlibQuantumEntanglement.Papers.QubitGraph18
