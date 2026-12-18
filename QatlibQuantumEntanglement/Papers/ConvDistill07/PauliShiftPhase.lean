module

public import Mathlib.Data.Bool.Basic

/-!
# Shifted Pauli commutation phases

ArXiv:0708.3699v2, §IV A Eqs. (20)–(51): a pair `(z,x)` of bits records a Pauli operator
up to phase.  Odd symplectic parity is the anticommutation phase of a selected shift.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConvDistill07

/-- Symplectic parity of two single-qubit Pauli operators in `(Z,X)` coordinates. -/
def symplecticEntry (u v : Bool × Bool) : Bool := xor (u.1 && v.2) (u.2 && v.1)

/-- Commutation parity of two equally long Pauli sequences. -/
def shiftParity (u v : List (Bool × Bool)) : Bool :=
  (u.zip v).foldr (fun p phase => xor (symplecticEntry p.1 p.2) phase) false

/-- Symplectic parity vanishes for equal Pauli operators. -/
theorem symplecticEntry_self (u : Bool × Bool) : symplecticEntry u u = false := by
  cases u
  simp [symplecticEntry, Bool.and_comm]

/-- Commutation parity exposes one leading pair. -/
theorem shiftParity_cons (a : Bool × Bool) (u : List (Bool × Bool)) :
    shiftParity (a :: u) (a :: u) = xor (symplecticEntry a a) (shiftParity u u) := rfl

/-- Every Pauli sequence has zero symplectic parity with itself at shift zero. -/
theorem shiftParity_self (u : List (Bool × Bool)) : shiftParity u u = false := by
  induction u with
  | nil => rfl
  | cons a t ih => rw [shiftParity_cons, symplecticEntry_self, ih]; rfl

/-- An identity frame padding the finite support of a shifted sequence. -/
def exampleI : List (Bool × Bool) :=
  [(false, false), (false, false), (false, false), (false, false)]

/-- The two adjacent frames of the first generator in Example 4. -/
def exampleU₁ : List (Bool × Bool) :=
  [(true, false), (false, true), (true, false), (false, false)]

/-- The second frame of the first generator in Example 4. -/
def exampleU₂ : List (Bool × Bool) :=
  [(true, false), (true, false), (false, false), (true, false)]

/-- The two adjacent frames of the second generator in Example 4. -/
def exampleV₁ : List (Bool × Bool) :=
  [(false, true), (true, true), (false, true), (false, false)]

/-- The second frame of the second generator in Example 4. -/
def exampleV₂ : List (Bool × Bool) :=
  [(false, true), (false, true), (false, false), (false, true)]

/-- The first generator commutes with itself at shift zero. -/
theorem example4_u_zero : shiftParity (exampleU₁ ++ exampleU₂) (exampleU₁ ++ exampleU₂) = false :=
  shiftParity_self _

/-- The first generator anticommutes with its one-frame shift in Example 4. -/
theorem example4_u_left_one :
    shiftParity (exampleU₁ ++ exampleU₂) (exampleU₂ ++ exampleI) = true := by decide

/-- The two generators commute at shift zero in Example 4. -/
theorem example4_cross_zero :
    shiftParity (exampleU₁ ++ exampleU₂) (exampleV₁ ++ exampleV₂) = false := by decide

/-- The first generator anticommutes with the second generator shifted by one frame. -/
theorem example4_cross_left_one :
    shiftParity (exampleU₁ ++ exampleU₂) (exampleV₂ ++ exampleI) = true := by decide

end QatlibQuantumEntanglement.Papers.ConvDistill07
