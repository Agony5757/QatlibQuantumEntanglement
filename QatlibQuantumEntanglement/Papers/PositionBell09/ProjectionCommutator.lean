module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Algebra of two position projections

Kiukas and Werner, arXiv:0912.3740v1, Eqs. (5)–(7). The formulas
hold for any two idempotents in a unital ring.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PositionBell09

variable {R : Type*} [Ring R]

/-- The central element of a pair of projections. -/
def central (P Q : R) : R := (P - Q) * (P - Q)

/-- The commutator before scaling the projections to signed outcomes. -/
def commutator (P Q : R) : R := P * Q - Q * P

private theorem central_eq (P Q : R) (hp : P * P = P) (hq : Q * Q = Q) :
    central P Q = P + Q - P * Q - Q * P := by
  unfold central
  rw [sub_mul, mul_sub, mul_sub, hp, hq]
  noncomm_ring

/-- The difference squared commutes with the first projection. -/
theorem central_comm_left (P Q : R) (hp : P * P = P) (hq : Q * Q = Q) :
    central P Q * P = P * central P Q := by
  rw [central_eq P Q hp hq]
  simp only [sub_mul, mul_sub, add_mul, mul_add, ← mul_assoc, hp]
  rw [mul_assoc Q P P, hp]
  noncomm_ring

/-- The difference squared commutes with the second projection. -/
theorem central_comm_right (P Q : R) (hp : P * P = P) (hq : Q * Q = Q) :
    central P Q * Q = Q * central P Q := by
  have h : central P Q = central Q P := by unfold central; noncomm_ring
  rw [h]
  exact central_comm_left Q P hq hp

/-- The signed observation corresponding to an idempotent is involutory. -/
theorem observation_square (P : R) (hp : P * P = P) :
    (2 * P - 1) * (2 * P - 1) = 1 := by
  have he : (2 * P - 1) * (2 * P - 1) = 4 * (P * P) - 4 * P + 1 := by
    simp only [show (4 : R) = 2 + 2 by norm_num, add_mul, two_mul]
    noncomm_ring
  rw [he, hp, sub_self, zero_add]

/-- Mapping a projection to a signed observation scales the commutator
by four, as used in the position-measurement CHSH operator. -/
theorem observation_commutator (P Q : R) :
    commutator (2 * P - 1) (2 * Q - 1) = 4 * commutator P Q := by
  unfold commutator
  simp only [show (4 : R) = 2 + 2 by norm_num, add_mul, two_mul]
  noncomm_ring

/-- The negative square of the projection commutator is the product
(C(1-C)) of the central elements. -/
theorem commutator_square (P Q : R) (hp : P * P = P) (hq : Q * Q = Q) :
    -(commutator P Q * commutator P Q) = central P Q * (1 - central P Q) := by
  rw [central_eq P Q hp hq]
  unfold commutator
  have PP (X : R) : P * (P * X) = P * X := by rw [← mul_assoc, hp]
  have QQ (X : R) : Q * (Q * X) = Q * X := by rw [← mul_assoc, hq]
  have PP' (X : R) : X * P * P = X * P := by rw [mul_assoc, hp]
  have QQ' (X : R) : X * Q * Q = X * Q := by rw [mul_assoc, hq]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, hp, hq, PP, QQ, PP', QQ']
  simp only [mul_assoc, PP, QQ]
  noncomm_ring

end QatlibQuantumEntanglement.Papers.PositionBell09
