module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Translation-related equal Bell scores and the monogamy bound

Sun et al., arXiv:1308.0131v1, §II and Eq. (2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TransPerfect13

variable {G : Type*} [AddCommGroup G]

/-- A nonzero separation whose double is nonzero has three distinct
sites along two consecutive displacements. -/
theorem distinct_translate (i d : G) (hd : d≠0) (h₂ : d+d≠0) :
    i≠i+d ∧ i+d≠i+d+d ∧ i≠i+d+d := by
  have step (j : G) : j≠j+d := by
    intro h
    apply hd
    exact add_left_cancel (show j+d=j+0 by simpa using h.symm)
  exact ⟨step i,step (i+d),fun h => h₂ (add_left_cancel
    (show i+(d+d)=i+0 by simpa [← add_assoc] using h.symm))⟩

/-- A single translation maps the first pair to the next pair with
the same offset. -/
theorem translated_pair (F : G → G → ℝ)
    (h : ∀ i j d, F (i+d) (j+d)=F i j) (i d : G) :
    F i (i+d)=F (i+d) (i+d+d) :=
  (h i (i+d) d).symm

/-- For any pair whose double displacement is nonzero, translation
invariance and the three-site squared monogamy inequality bound its
CHSH value by two. -/
theorem translated_abs_le_two (F : G → G → ℝ)
    (h : ∀ i j d, F (i+d) (j+d)=F i j)
    (hmono : ∀ i j k, i≠j → j≠k → i≠k → (F i j)^2+(F j k)^2≤8)
    (i d : G) (hd : d≠0) (h₂ : d+d≠0) :
    |F i (i+d)|≤2 := by
  rcases distinct_translate i d hd h₂ with ⟨hij,hjk,hik⟩
  have hu := hmono i (i+d) (i+d+d) hij hjk hik
  rw [← translated_pair F h i d] at hu
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp
  rw [sq_abs]
  linarith

end QatlibQuantumEntanglement.Papers.TransPerfect13
