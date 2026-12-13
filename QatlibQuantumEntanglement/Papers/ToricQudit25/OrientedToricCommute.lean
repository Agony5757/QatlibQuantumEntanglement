module

public import QatlibQuantumEntanglement.Papers.QuditGraph22.FiniteWeylPhase
import Mathlib.Tactic.Ring

/-!
# Orientation cancellation between toric shifts and phases

ArXiv:2512.00146v1, §II A, Eqs. (3)–(4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ToricQudit25

open QatlibQuantumEntanglement.Papers.QuditGraph22

/-- The exponent pairing between the signed plaquette labels and
an edge configuration. -/
def pairing {E R : Type*} [Fintype E] [CommRing R] (z x : E → R) : R :=
  ∑ e, z e * x e

/-- The plaquette diagonal phase uses the character of the signed
sum of the edge labels. -/
def plaquette {E R : Type*} [Fintype E] [CommRing R] (χ : R → ℂ) (z : E → R)
    (v : (E → R) → ℂ) (x : E → R) : ℂ :=
  phaseOp (fun a => χ (pairing z a)) v x

/-- The oriented commutation factor is the character of the signed
intersection pairing. -/
theorem intersection_phase {E R : Type*} [Fintype E] [CommRing R]
    (χ : R → ℂ) (hχ : ∀ a b, χ (a+b) = χ a * χ b)
    (z t : E → R) (v : (E → R) → ℂ) (x : E → R) :
    plaquette χ z (shift t v) x = χ (pairing z t) * shift t (plaquette χ z v) x := by
  refine phase_shift (fun a => χ (pairing z a)) ?_ t v x
  intro a b
  have h : pairing z (a+b) = pairing z a + pairing z b := by
    simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h, hχ]

/-- A star and plaquette with zero signed intersection commute,
in particular disjoint supports and the two-edge cancellation case. -/
theorem commute_of_balanced_intersection {E R : Type*} [Fintype E] [CommRing R]
    (χ : R → ℂ) (hχ : ∀ a b, χ (a+b) = χ a * χ b) (hzero : χ 0 = 1)
    (z t : E → R) (h : pairing z t = 0) (v : (E → R) → ℂ) (x : E → R) :
    plaquette χ z (shift t v) x = shift t (plaquette χ z v) x := by
  rw [intersection_phase χ hχ, h, hzero, one_mul]

/-- With both common edges oriented oppositely in one of the two
operators, the signed intersection vanishes over every local modulus. -/
theorem two_edge_cancellation {R : Type*} [CommRing R] (a b : R) :
    pairing (![a,a] : Fin 2 → R) ![b,-b] = 0 := by
  simp [pairing, Fin.sum_univ_two]

end QatlibQuantumEntanglement.Papers.ToricQudit25
