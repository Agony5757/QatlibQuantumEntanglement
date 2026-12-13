module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact coordinate relations of the tilted two-qubit target

Yang and Navascués, arXiv:1210.4409v2, Eq. (4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AnyQubitSelf12

/-- The real target amplitudes, with Schmidt components in matching bits. -/
noncomputable def target (c s : ℝ) : Bool × Bool → ℝ
  | (false, false) => c
  | (true, true) => s
  | _ => 0

/-- The action of the left Pauli Z on these coordinates. -/
noncomputable def zLeft (ψ : Bool × Bool → ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then -ψ i else ψ i

/-- The action of the right Pauli Z on these coordinates. -/
noncomputable def zRight (ψ : Bool × Bool → ℝ) (i : Bool × Bool) : ℝ :=
  if i.2 then -ψ i else ψ i

/-- The action of the left Pauli X on these coordinates. -/
def xLeft (ψ : Bool × Bool → ℝ) (i : Bool × Bool) : ℝ := ψ (!i.1, i.2)

/-- The action of the right Pauli X on these coordinates. -/
def xRight (ψ : Bool × Bool → ℝ) (i : Bool × Bool) : ℝ := ψ (i.1, !i.2)

/-- The two state-vector relations in (4) hold for all the target amplitudes. -/
theorem target_relations (c s : ℝ) :
    zLeft (target c s) = zRight (target c s) ∧
    (fun i => s * xLeft (fun j => target c s j + zRight (target c s) j) i) =
      (fun i => c * xRight (fun j => target c s j - zLeft (target c s) j) i) := by
  constructor
  · funext i
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> simp [target, zLeft, zRight]
  · funext i
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> norm_num [target, zLeft, zRight, xLeft, xRight]; ring

/-- The squared target norm is exactly the sum of the two squared Schmidt components. -/
theorem target_norm (c s : ℝ) :
    (∑ i : Bool × Bool, target c s i ^ 2) = c ^ 2 + s ^ 2 := by
  simp [Fintype.sum_prod_type, target, add_comm]

end QatlibQuantumEntanglement.Papers.AnyQubitSelf12
