module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary joint probabilities and their moment coordinates

Liang, arXiv:0810.5400v1, §3.2.1 and the two-party dichotomic case.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LiangBell08

/-- The two outcomes are signs, with true encoding minus one. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The signed mean of Alice's outcome in one setting pair. -/
def alice (p : Bool → Bool → ℝ) : ℝ :=
  p false false + p false true - p true false - p true true

/-- The signed mean of Bob's outcome in one setting pair. -/
def bob (p : Bool → Bool → ℝ) : ℝ :=
  p false false - p false true + p true false - p true true

/-- The signed product expectation for one pair of settings. -/
def corr (p : Bool → Bool → ℝ) : ℝ :=
  p false false - p false true - p true false + p true true

/-- Exact inverse coordinates for a normalized binary behavior. -/
noncomputable def fromMoments (x y z : ℝ) (a b : Bool) : ℝ :=
  (1 + sign a * x + sign b * y + sign a * sign b * z) / 4

/-- The two marginals and correlation determine all four probabilities,
for every normalized binary table. -/
theorem fromMoments_roundtrip (p : Bool → Bool → ℝ)
    (hn : p false false + p false true + p true false + p true true = 1) (a b : Bool) :
    fromMoments (alice p) (bob p) (corr p) a b = p a b := by
  cases a <;> cases b <;> norm_num [fromMoments, sign, alice, bob, corr] <;> linarith

/-- Reconstructing a table from any three coordinates yields a normalized
table with exactly those moments. -/
theorem moments_roundtrip (x y z : ℝ) :
    let p := fromMoments x y z
    (p false false + p false true + p true false + p true true = 1) ∧
      alice p = x ∧ bob p = y ∧ corr p = z := by
  norm_num [fromMoments, sign, alice, bob, corr]
  constructor
  · linarith
  · exact ⟨by linarith, by linarith, by linarith⟩

/-- A setting-independent first moment on each side gives exactly the
setting-independent binary marginal on that side after reconstruction. -/
theorem recovered_marginals (x y z : ℝ) (a b : Bool) :
    fromMoments x y z a false + fromMoments x y z a true = (1 + sign a * x) / 2 ∧
    fromMoments x y z false b + fromMoments x y z true b = (1 + sign b * y) / 2 := by
  cases a <;> cases b <;> norm_num [fromMoments, sign] <;> constructor <;> linarith

end QatlibQuantumEntanglement.Papers.LiangBell08
