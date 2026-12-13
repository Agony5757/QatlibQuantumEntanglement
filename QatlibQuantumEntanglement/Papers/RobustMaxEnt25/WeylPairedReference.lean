module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The canonical matched Weyl action on the reference maximally entangled vector

ArXiv:2508.01071v1, Eqs. (4), (8)–(12).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RobustMaxEnt25

/-- The two equal computational labels of a maximally entangled vector,
with an arbitrary common normalization. -/
def bellVector {d : ℕ} (c : ℂ) (i j : ZMod d) : ℂ :=
  if i=j then c else 0

/-- The simultaneous Weyl shift and conjugate phase on the two local
coordinates. The global scalar phase of the first Weyl is paired with
its complex conjugate on the second side. -/
noncomputable def pairedWeyl {d : ℕ} [NeZero d] (s t : ZMod d) (p : ℂ)
    (v : ZMod d → ZMod d → ℂ) (i j : ZMod d) : ℂ :=
  (p * ZMod.stdAddChar (t*(i-s))) *
    star (p * ZMod.stdAddChar (t*(j-s))) * v (i-s) (j-s)

private theorem character_unit {d : ℕ} [NeZero d] (a : ZMod d) :
    ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
  rw [ZMod.stdAddChar_apply]
  change (ZMod.toCircle a : ℂ) * (starRingEnd ℂ) (ZMod.toCircle a : ℂ) = 1
  rw [Complex.mul_conj, Circle.normSq_coe]
  rfl

/-- Every canonical Weyl and its conjugate preserve the actual
diagonal-support Bell vector. -/
theorem paired_weyl_fixes {d : ℕ} [NeZero d] (s t : ZMod d) (p c : ℂ)
    (hp : p * star p = 1) (i j : ZMod d) :
    pairedWeyl s t p (bellVector c) i j = bellVector c i j := by
  by_cases h : i=j
  · subst j
    rw [pairedWeyl, bellVector, bellVector, ite_eq_left rfl, ite_eq_left rfl, star_mul]
    have hs : p * ZMod.stdAddChar (t*(i-s)) *
        (star (ZMod.stdAddChar (t*(i-s))) * star p) = 1 := by
      calc
        _ = (p*star p) * (ZMod.stdAddChar (t*(i-s)) *
          star (ZMod.stdAddChar (t*(i-s)))) := by ac_rfl
        _ = _ := by rw [hp, character_unit, mul_one]
    rw [hs, one_mul]
  · have h' : i-s ≠ j-s := fun h' => h (sub_left_injective h')
    simp [pairedWeyl, bellVector, h, h']

end QatlibQuantumEntanglement.Papers.RobustMaxEnt25
