module

public import QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enhanced realignment and augmented correlation matrices

Sarbicki, Scala and Chruściński, arXiv:2002.00646v2,
Proposition 1, Eqs. (13)–(16) and the scalar optimization after Eq. (34).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EnhRealign20

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The augmented correlation matrix in Eq. (8), after scaling the
identity coordinates in the local orthonormal bases. -/
noncomputable def weightedCorrelation (dA dB x y : ℝ) (r : I → ℂ) (s : J → ℂ)
    (C : Matrix I J ℂ) : Matrix (Unit ⊕ I) (Unit ⊕ J) ℂ :=
  Matrix.of fun
    | .inl _, .inl _ => (x / Real.sqrt dA : ℝ) * (y / Real.sqrt dB : ℝ)
    | .inl _, .inr j => ((x / Real.sqrt dA : ℝ) : ℂ) * s j
    | .inr i, .inl _ => r i * ((y / Real.sqrt dB : ℝ) : ℂ)
    | .inr i, .inr j => C i j

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- Equation (13) writes the weighted correlation as the rank-one marginal
contribution plus the zero-padded centered correlation. -/
theorem weightedCorrelation_eq (dA dB x y : ℝ) (r : I → ℂ) (s : J → ℂ) (C : Matrix I J ℂ) :
    weightedCorrelation dA dB x y r s C =
      vecMulVec (Sum.elim (fun _ : Unit => ((x / Real.sqrt dA : ℝ) : ℂ)) r)
        (Sum.elim (fun _ : Unit => ((y / Real.sqrt dB : ℝ) : ℂ)) s) +
      fromBlocks 0 0 0 (C - vecMulVec r s) := by
  ext1 i j
  cases i <;> cases j <;>
    simp [weightedCorrelation, Matrix.vecMulVec_apply]

private theorem sqrt_add_product_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt b + Real.sqrt c * Real.sqrt d ≤ Real.sqrt (a + c) * Real.sqrt (b + d) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hc), Real.sq_sqrt (add_nonneg hb hd)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd,
    sq_nonneg (Real.sqrt a * Real.sqrt d - Real.sqrt c * Real.sqrt b)]

private theorem scalarStack_sq {L : Type*} [Fintype L] {d : ℝ} (hd : 0 < d)
    (x : ℝ) (u : L → ℂ) :
    coefficientNorm (Sum.elim (fun _ : Unit => ((x / Real.sqrt d : ℝ) : ℂ)) u) ^ 2 =
      x ^ 2 / d + coefficientNorm u ^ 2 := by
  rw [coefficientNorm_sumElim, Real.sq_sqrt (by positivity), coefficientNorm_sq]
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt hd.le, pow_two]

/-- Proposition 1. The centered trace-norm bound implies every
weighted correlation bound in Eq. (8). The marginal purity defects are
nonnegative by Eq. (14) for density operators. -/
theorem weightedCorrelation_traceNorm_le_of_enhanced
    {dA dB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB)
    (x y : ℝ) (r : I → ℂ) (s : J → ℂ) (C : Matrix I J ℂ)
    (hr : 0 ≤ 1 - 1 / dA - coefficientNorm r ^ 2)
    (hs : 0 ≤ 1 - 1 / dB - coefficientNorm s ^ 2)
    (henhanced : (C - vecMulVec r s).traceNorm ≤
      Real.sqrt (1 - 1 / dA - coefficientNorm r ^ 2) *
        Real.sqrt (1 - 1 / dB - coefficientNorm s ^ 2)) :
    (weightedCorrelation dA dB x y r s C).traceNorm ≤
      Real.sqrt ((dA - 1 + x ^ 2) / dA) * Real.sqrt ((dB - 1 + y ^ 2) / dB) := by
  let a := x ^ 2 / dA + coefficientNorm r ^ 2
  let b := y ^ 2 / dB + coefficientNorm s ^ 2
  let c := 1 - 1 / dA - coefficientNorm r ^ 2
  let d := 1 - 1 / dB - coefficientNorm s ^ 2
  let u := Sum.elim (fun _ : Unit => ((x / Real.sqrt dA : ℝ) : ℂ)) r
  let v := Sum.elim (fun _ : Unit => ((y / Real.sqrt dB : ℝ) : ℂ)) s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hu : coefficientNorm u = Real.sqrt a := by
    have h := scalarStack_sq hdA x r
    change coefficientNorm u ^ 2 = a at h
    rw [← h, Real.sqrt_sq (coefficientNorm_nonneg _)]
  have hv : coefficientNorm v = Real.sqrt b := by
    have h := scalarStack_sq hdB y s
    change coefficientNorm v ^ 2 = b at h
    rw [← h, Real.sqrt_sq (coefficientNorm_nonneg _)]
  rw [weightedCorrelation_eq]
  change (vecMulVec u v + fromBlocks 0 0 0 (C - vecMulVec r s)).traceNorm ≤ _
  have hpad : (fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (C - vecMulVec r s)).traceNorm =
      (C - vecMulVec r s).traceNorm := traceNorm_zeroPadded _
  have hnorm : (vecMulVec u v).traceNorm = Real.sqrt a * Real.sqrt b := by
    rw [traceNorm_vecMulVec]
    change coefficientNorm u * coefficientNorm v = _
    rw [hu, hv]
  have hcombine := (rectangular_traceNorm_add_le (vecMulVec u v)
    (fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (C - vecMulVec r s)))
  rw [hnorm, hpad] at hcombine
  have h₁ : a + c = (dA - 1 + x ^ 2) / dA := by dsimp [a, c]; field_simp; ring
  have h₂ : b + d = (dB - 1 + y ^ 2) / dB := by dsimp [b, d]; field_simp; ring
  rw [← h₁, ← h₂]
  exact hcombine.trans ((add_le_add le_rfl henhanced).trans (sqrt_add_product_le ha hb hr hs))

/-- For positive purity defects, the scalar part of the optimized
limiting witness has the geometric mean as its minimum. -/
theorem limitingWitness_scalar_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLeast {t : ℝ | ∃ w : ℝ, 0 < w ∧ t = (w * a + b / w) / 2}
      (Real.sqrt a * Real.sqrt b) := by
  let u := Real.sqrt a
  let v := Real.sqrt b
  have hu : 0 < u := Real.sqrt_pos.2 ha
  have hv : 0 < v := Real.sqrt_pos.2 hb
  have hua : u ^ 2 = a := Real.sq_sqrt ha.le
  have hvb : v ^ 2 = b := Real.sq_sqrt hb.le
  constructor
  · refine ⟨v / u, div_pos hv hu, ?_⟩
    change u * v = (v / u * a + b / (v / u)) / 2
    rw [← hua, ← hvb]
    field_simp
    ring
  · rintro _ ⟨w, hw, rfl⟩
    have hprod : Real.sqrt (w * a) * Real.sqrt (b / w) =
        Real.sqrt a * Real.sqrt b := by
      rw [← Real.sqrt_mul (mul_nonneg hw.le ha.le), ← Real.sqrt_mul ha.le]
      congr 1
      field_simp
    nlinarith [sq_nonneg (Real.sqrt (w * a) - Real.sqrt (b / w)), hprod,
      Real.sq_sqrt (mul_nonneg hw.le ha.le), Real.sq_sqrt (div_nonneg hb.le hw.le)]

end QatlibQuantumEntanglement.Papers.EnhRealign20
