module

public import QatlibQuantumEntanglement.Papers.OpticDisord25.CoincidenceCorrelations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The four-photon conditional phase fringe

ArXiv:2507.07756v1, Eqs. (2)–(6) and the CHSH phase settings.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.UnentPhot25

open Real

/-- The two phase settings and common positive count scale in the
interference model. V is its visibility. -/
noncomputable def count (k V a b : ℝ) : ℝ := k*(1+V*cos (a+b))

/-- The four coincidence counts use a π flip on each negative outcome. -/
noncomputable def correlation (k V a b : ℝ) : ℝ :=
  OpticDisord25.correlation (count k V a b) (count k V a (b+π))
    (count k V (a+π) b) (count k V (a+π) (b+π))

/-- Phase flips leave a constant normalizing denominator and give the
exact cosine-of-the-sum correlation. -/
theorem correlation_eq (k V a b : ℝ) (hk : 0 < k) :
    correlation k V a b = V*cos (a+b) := by
  unfold correlation count
  rw [OpticDisord25.correlation_scale _ _ _ _ _ hk,
    show a+(b+π)=a+b+π by ring, show a+π+b=a+b+π by ring,
    show a+π+(b+π)=a+b+π+π by ring]
  simp only [cos_add_pi,neg_neg]
  unfold OpticDisord25.correlation
  have hd : (1+V*cos (a+b))+(1+V*(-cos (a+b)))+(1+V*(-cos (a+b)))+
      (1+V*cos (a+b))=4 := by ring
  rw [hd]
  ring

/-- The pair of normalized rates for either observed Alice sign sums
to one half for every pair of phase settings. -/
theorem marginal_eq_half (k V a b : ℝ) (hk : 0 < k) :
    (count k V a b+count k V a (b+π)) /
      (count k V a b+count k V a (b+π)+count k V (a+π) b+count k V (a+π) (b+π)) = 1/2 := by
  unfold count
  rw [show a+(b+π)=a+b+π by ring, show a+π+b=a+b+π by ring,
    show a+π+(b+π)=a+b+π+π by ring]
  simp only [cos_add_pi,neg_neg]
  have ha : k*(1+V*cos (a+b))+k*(1+V*(-cos (a+b)))=2*k := by ring
  rw [ha]
  have hb : 2*k+k*(1+V*(-cos (a+b)))+k*(1+V*cos (a+b))=4*k := by ring
  rw [hb]
  field_simp [ne_of_gt hk]
  ring

/-- Four explicit phases in the conditional fringe model give 2√2 V. -/
theorem chsh_attained (k V : ℝ) (hk : 0 < k) :
    correlation k V 0 (-(π/4)) + correlation k V 0 (π/4) +
      correlation k V (π/2) (-(π/4)) - correlation k V (π/2) (π/4) =
        2*sqrt 2*V := by
  simp only [correlation_eq _ _ _ _ hk,zero_add,cos_neg]
  rw [show π/2+ -(π/4)=π/4 by ring,show π/2+π/4=π-π/4 by ring,
    cos_pi_sub,cos_pi_div_four]
  ring

end QatlibQuantumEntanglement.Papers.UnentPhot25
