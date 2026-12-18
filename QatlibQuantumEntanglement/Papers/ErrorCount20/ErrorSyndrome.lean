module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite fidelity ensembles and modular error syndromes

ArXiv:2011.07084v2, Eqs. (7), (20)–(23), (28)–(40) and (64).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ErrorCount20

/-- Average local fidelity for a Bell-diagonal ensemble, indexed by its number of good pairs. -/
noncomputable def localFidelity {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ :=
  (∑ k : Fin (m + 1), ((k : ℕ) : ℝ) * w k) / m

/-- Global fidelity is the weight on the configuration with no errors. -/
def globalFidelity {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ := w (Fin.last m)

/-- Global fidelity cannot exceed local fidelity for nonnegative weights. -/
theorem global_le_local {m : ℕ} (hm : 0 < m) (w : Fin (m + 1) → ℝ)
    (hw : ∀ k, 0 ≤ w k) : globalFidelity w ≤ localFidelity w := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [localFidelity, globalFidelity, Fin.sum_univ_castSucc]
  simp only [Fin.val_last]
  rw [le_div_iff₀ hmR]
  have hnonneg : 0 ≤ ∑ k : Fin m, ((k.castSucc : Fin (m + 1)) : ℝ) * w k.castSucc := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (by positivity) (hw k.castSucc)
  nlinarith

/-- The tight upper bound on local fidelity, given global fidelity and m output pairs. -/
theorem local_le_upper {m : ℕ} (hm : 0 < m) (w : Fin (m + 1) → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : (∑ k, w k) = 1) :
    localFidelity w ≤ 1 - (1 - globalFidelity w) / m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [localFidelity, globalFidelity, Fin.sum_univ_castSucc]
  simp only [Fin.val_last]
  rw [div_le_iff₀ hmR]
  have hweight : (∑ k : Fin m, w k.castSucc) = 1 - w (Fin.last m) := by
    rw [Fin.sum_univ_castSucc] at hsum
    linarith
  have hbound :
      (∑ k : Fin m, ((k.castSucc : Fin (m + 1)) : ℝ) * w k.castSucc) ≤
        ((m : ℝ) - 1) * (1 - w (Fin.last m)) := by
    calc
      (∑ k : Fin m, ((k.castSucc : Fin (m + 1)) : ℝ) * w k.castSucc) ≤
          ∑ k : Fin m, ((m : ℝ) - 1) * w k.castSucc := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ (hw k.castSucc)
        have hk : (k : ℕ) + 1 ≤ m := Nat.succ_le_of_lt k.isLt
        have hkR : ((k : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
        dsimp
        linarith
      _ = ((m : ℝ) - 1) * (1 - w (Fin.last m)) := by
        rw [← Finset.mul_sum, hweight]
  have hid : (1 - (1 - w (Fin.last m)) / (m : ℝ)) * (m : ℝ) =
      (m : ℝ) - 1 + w (Fin.last m) := by
    field_simp [ne_of_gt hmR]
    ring
  rw [hid]
  nlinarith [hbound]

/-- The expected number of errors for independent inputs. -/
def expectedErrors (n : ℕ) (F : ℝ) : ℝ := n * (1 - F)

/-- Expected errors vanish at unit fidelity. -/
theorem expectedErrors_perfect (n : ℕ) : expectedErrors n 1 = 0 := by
  norm_num [expectedErrors]

/-- The three computational-basis alternatives after the alternative depolarization. -/
inductive DampingError where
  | good
  | zeroOne
  | oneZero
  deriving DecidableEq

/-- A desired pair has zero syndrome; 01 counts up and 10 counts down. -/
def errorValue (d : ℕ) : DampingError → ZMod d
  | .good => 0
  | .zeroOne => 1
  | .oneZero => -1

/-- The modular syndrome produced by repeated bilateral counter gates. -/
def syndrome (d : ℕ) (errors : List DampingError) : ZMod d :=
  -(errors.map (errorValue d)).sum

/-- The desired state leaves the auxiliary counter unchanged. -/
theorem syndrome_good (d : ℕ) : syndrome d [.good] = 0 := by
  simp [syndrome, errorValue]

/-- A 01 error increments the count. -/
theorem syndrome_zeroOne (d : ℕ) : syndrome d [.zeroOne] = -1 := by
  simp [syndrome, errorValue]

/-- A 10 error decrements the count. -/
theorem syndrome_oneZero (d : ℕ) : syndrome d [.oneZero] = 1 := by
  simp [syndrome, errorValue]

/-- Opposite errors cancel in the modular syndrome without identifying the configuration. -/
theorem opposite_pair_ambiguous (d : ℕ) :
    syndrome d [.zeroOne, .oneZero] = syndrome d [] ∧ ([.zeroOne, .oneZero] : List DampingError) ≠ [] := by
  simp [syndrome, errorValue]

/-- Position-weighted syndrome produced by the error-position gate. -/
def positionSyndrome (d : ℕ) (errors : List (ℕ × DampingError)) : ZMod d :=
  -(errors.map fun item => (item.1 + 1 : ZMod d) * errorValue d item.2).sum

/-- One 01 error at zero-based position j gives position index -(j+1). -/
theorem positionSyndrome_one (d : ℕ) (j : ℕ) :
    positionSyndrome d [(j, .zeroOne)] = -(j + 1 : ZMod d) := by
  simp [positionSyndrome, errorValue]

/-- Correcting a located phase bit is an involution. -/
theorem phaseCorrection_involutive (phase : Bool) : (!(!phase)) = phase := by
  cases phase <;> rfl

/-- One-error localization consumes log2(n) ebits in the printed resource convention. -/
noncomputable def oneErrorResource (n : ℝ) : ℝ := Real.log n / Real.log 2

/-- Two-error localization starts with an auxiliary of dimension 2n-3. -/
noncomputable def twoErrorInitialResource (n : ℝ) : ℝ := Real.log (2 * n - 3) / Real.log 2

/-- The two-error auxiliary dimension at n=8 is thirteen. -/
theorem twoError_auxiliary_eight : (2 * (8 : ℝ) - 3) = 13 := by
  norm_num

end QatlibQuantumEntanglement.Papers.ErrorCount20
