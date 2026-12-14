module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Qubit Bloch Born formula and BB84 determinant witness

ArXiv:1410.2790v2, p. 2, Eqs. (1)–(4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SelfRnd14

/-- Euclidean inner product on 3-dimensional Bloch vectors. -/
def blochDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Qubit Born probability `p(b | x, y) = (1 + b S_x · T_y) / 2` from Eq. (1). -/
noncomputable def blochBorn (S T : Fin 3 → ℝ) (b : Bool) : ℝ :=
  (1 + (if b then (1 : ℝ) else -1) * blochDot S T) / 2

/-- Outcome probabilities for `b = +1` and `b = -1` sum to `1`. -/
theorem blochBorn_sum (S T : Fin 3 → ℝ) :
    blochBorn S T true + blochBorn S T false = 1 := by
  simp [blochBorn]
  ring

/-- The `2 × 2` determinant witness `W` from Eq. (4). -/
noncomputable def detWitness (p : Fin 4 → Fin 2 → ℝ) : ℝ :=
  (p 0 0 - p 1 0) * (p 2 1 - p 3 1) - (p 2 0 - p 3 0) * (p 0 1 - p 1 1)

/-- Evaluating `W` on Bloch-model probabilities yields the determinant of
`(S₀ - S₁, S₂ - S₃)` paired with `(T₀, T₁)` divided by `4`. -/
theorem detWitness_bloch (S : Fin 4 → Fin 3 → ℝ) (T : Fin 2 → Fin 3 → ℝ) :
    detWitness (fun x y => blochBorn (S x) (T y) true) =
      ((blochDot (S 0) (T 0) - blochDot (S 1) (T 0)) *
        (blochDot (S 2) (T 1) - blochDot (S 3) (T 1)) -
       (blochDot (S 2) (T 0) - blochDot (S 3) (T 0)) *
        (blochDot (S 0) (T 1) - blochDot (S 1) (T 1))) / 4 := by
  simp [detWitness, blochBorn]
  ring

/-- Standard `x̂` Bloch vector. -/
def xHat : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Standard `ẑ` Bloch vector. -/
def zHat : Fin 3 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Ideal BB84 preparations `S₀ = -S₁ = ẑ`, `S₂ = -S₃ = x̂`. -/
def bb84State : Fin 4 → Fin 3 → ℝ
  | 0 => zHat
  | 1 => fun i => -zHat i
  | 2 => xHat
  | 3 => fun i => -xHat i

/-- Ideal BB84 measurement axes `T₀ = ẑ`, `T₁ = x̂`. -/
def bb84Axis : Fin 2 → Fin 3 → ℝ
  | 0 => zHat
  | 1 => xHat

/-- The ideal BB84 preparations and measurements attain the maximal witness value `W = 1`. -/
theorem bb84_witness_eq_one :
    detWitness (fun x y => blochBorn (bb84State x) (bb84Axis y) true) = 1 := by
  rw [detWitness_bloch]
  simp [bb84State, bb84Axis, blochDot, xHat, zHat]
  norm_num

end QatlibQuantumEntanglement.Papers.SelfRnd14
