module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complementarity control and distillation error bounds

ArXiv:0704.3661v1, Theorems 1–4. These are the scalar error conversions;
the operational protocols and asymptotic yield identities remain review obligations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.KeyEntangle07

/-- The key-imperfection bound obtained from quantum-channel complementary control. -/
noncomputable def quantumKeyBound (δZ δX : ℝ) : ℝ := 2 * δZ + 2 * Real.sqrt δX

/-- The key bound is nonnegative on the physical error domain. -/
theorem quantumKeyBound_nonneg {δZ δX : ℝ} (hZ : 0 ≤ δZ) (_hX : 0 ≤ δX) :
    0 ≤ quantumKeyBound δZ δX := by
  unfold quantumKeyBound
  positivity

/-- Perfect complementary control gives a perfect key bound. -/
theorem quantumKeyBound_zero : quantumKeyBound 0 0 = 0 := by
  norm_num [quantumKeyBound]

/-- Z-error used in the converse from key distillation to quantum control. -/
noncomputable def keyToQuantumZ (δkey : ℝ) : ℝ := δkey / 2

/-- X-error used in the converse from key distillation to quantum control. -/
noncomputable def keyToQuantumX (δkey : ℝ) : ℝ := δkey - (δkey / 2) ^ 2

/-- The converse X-error is nonnegative up to the printed algebraic endpoint four. -/
theorem keyToQuantumX_nonneg {δkey : ℝ} (h0 : 0 ≤ δkey) (h4 : δkey ≤ 4) :
    0 ≤ keyToQuantumX δkey := by
  have h := mul_nonneg h0 (sub_nonneg.mpr h4)
  unfold keyToQuantumX
  nlinarith

/-- A perfect key gives perfect quantum-control errors. -/
theorem keyToQuantum_zero :
    keyToQuantumZ 0 = 0 ∧ keyToQuantumX 0 = 0 := by
  norm_num [keyToQuantumZ, keyToQuantumX]

/-- The printed X-error is a square about the perfect-control value. -/
theorem keyToQuantumX_eq_square (δkey : ℝ) :
    keyToQuantumX δkey = 1 - (1 - δkey / 2) ^ 2 := by
  unfold keyToQuantumX
  ring

/-- The converse Z-error is at most the key imperfection. -/
theorem keyToQuantumZ_le_key {δkey : ℝ} (h : 0 ≤ δkey) :
    keyToQuantumZ δkey ≤ δkey := by
  unfold keyToQuantumZ
  linarith

/-- Entanglement-imperfection bound obtained from classical-channel complementary control. -/
noncomputable def classicalEntBound (δZ δX : ℝ) : ℝ :=
  4 * Real.sqrt (δZ * (1 - δZ)) + 2 * Real.sqrt δX

/-- The entanglement bound is nonnegative on the two-error domain. -/
theorem classicalEntBound_nonneg {δZ δX : ℝ} (hZ0 : 0 ≤ δZ) (hZ1 : δZ ≤ 1)
    (_hX : 0 ≤ δX) : 0 ≤ classicalEntBound δZ δX := by
  unfold classicalEntBound
  have hz : 0 ≤ δZ * (1 - δZ) := mul_nonneg hZ0 (sub_nonneg.mpr hZ1)
  positivity

/-- Perfect complementary control gives a perfect entanglement bound. -/
theorem classicalEntBound_zero : classicalEntBound 0 0 = 0 := by
  norm_num [classicalEntBound]

/-- Z-error used in the converse from entanglement distillation to classical control. -/
noncomputable def entToClassicalZ (δent : ℝ) : ℝ := δent / 2

/-- X-error used in the converse from entanglement distillation to classical control. -/
noncomputable def entToClassicalX (δent : ℝ) : ℝ := δent - (δent / 2) ^ 2

/-- The entanglement-converse X-error is nonnegative on the same algebraic domain. -/
theorem entToClassicalX_nonneg {δent : ℝ} (h0 : 0 ≤ δent) (h4 : δent ≤ 4) :
    0 ≤ entToClassicalX δent := by
  have h := mul_nonneg h0 (sub_nonneg.mpr h4)
  unfold entToClassicalX
  nlinarith

/-- A perfect entanglement input gives perfect classical-control errors. -/
theorem entToClassical_zero :
    entToClassicalZ 0 = 0 ∧ entToClassicalX 0 = 0 := by
  norm_num [entToClassicalZ, entToClassicalX]

/-- The entanglement-converse X-error has the same square form as the key-converse error. -/
theorem entToClassicalX_eq_square (δent : ℝ) :
    entToClassicalX δent = 1 - (1 - δent / 2) ^ 2 := by
  unfold entToClassicalX
  ring

/-- The entanglement-converse Z-error is at most the original imperfection. -/
theorem entToClassicalZ_le_ent {δent : ℝ} (h : 0 ≤ δent) :
    entToClassicalZ δent ≤ δent := by
  unfold entToClassicalZ
  linarith

end QatlibQuantumEntanglement.Papers.KeyEntangle07
