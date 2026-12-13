module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Conditional four-setting correlations under setting-specific selection

ArXiv:1702.05479v1, the finite event-conditioning step used in
the space-time CHSH discussion.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PostSpace17

/-- A pair of fixed hidden response bits. -/
abbrev Label := Bool × Bool

/-- A setting-pair dependent sample accepts the winning parity event. -/
def accepted (x y : Bool) (q : Label) : Prop := (q.1 ^^ q.2) = (x && y)

noncomputable instance (x y : Bool) (q : Label) : Decidable (accepted x y q) := by
  unfold accepted
  infer_instance

/-- Each underlying label has probability 1/4. -/
noncomputable def mass (x y : Bool) : ℝ := ∑ q : Label, if accepted x y q then 1/4 else 0

/-- The normalized sign-product mean on accepted labels. -/
noncomputable def correlation (x y : Bool) : ℝ :=
  (∑ q : Label, if accepted x y q then (if q.1=q.2 then 1/4 else -1/4) else 0) / mass x y

private theorem sum_bool {R : Type*} [AddCommMonoid R] (f : Bool → R) :
    ∑ a, f a = f false + f true := by
  classical
  have huniv : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [huniv]
  simp

/-- The setting-dependent selection accepts half the original ensemble
at each setting pair. -/
theorem mass_eq (x y : Bool) : mass x y = 1/2 := by
  cases x <;> cases y <;> norm_num [mass,accepted,Fintype.sum_prod_type,sum_bool]

/-- The conditional correlations match all four requested parities. -/
theorem correlation_eq (x y : Bool) :
    correlation x y = if x && y then -1 else 1 := by
  cases x <;> cases y <;> norm_num [correlation,mass_eq,accepted,Fintype.sum_prod_type,sum_bool]

/-- In the selected subensembles the four terms attain the algebraic
CHSH value. -/
theorem conditional_score :
    correlation false false + correlation false true + correlation true false -
      correlation true true = 4 := by norm_num [correlation_eq]

end QatlibQuantumEntanglement.Papers.PostSpace17
