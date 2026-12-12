module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Graph-state fidelity from two color settings

Liu, Li, Li and Yang, arXiv:2310.02922v1, Eqs. (1)–(4) and Algorithm 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BlindGraph23

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two-color witness in Eq. (1), with the projection onto passing
all generator tests within each color class. -/
def twoColorWitness (P Q : Matrix I I ℂ) : Matrix I I ℂ :=
  (3 : ℂ) • 1 - (2 : ℂ) • (P + Q)

private theorem projectionComplement_posSemidef {P : Matrix I I ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P) : (1 - P).PosSemidef := by
  have hs : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP.eq]
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP2]; noncomm_ring
  rw [← hs]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Two commuting color projections satisfy the operator inequality
behind Eq. (4). -/
theorem colorIntersection_lowerBound {P Q : Matrix I I ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hcomm : P * Q = Q * P) : (P * Q - (P + Q - 1)).PosSemidef := by
  let A := 1 - P
  let B := 1 - Q
  have hA : A.IsHermitian := Matrix.isHermitian_one.sub hP
  have hA2 : A * A = A := by
    change (1 - P) * (1 - P) = 1 - P
    calc
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = _ := by rw [hP2]; noncomm_ring
  have hAB : A * B = B * A := by
    change (1 - P) * (1 - Q) = (1 - Q) * (1 - P)
    calc
      _ = 1 - Q - P + P * Q := by noncomm_ring
      _ = 1 - P - Q + Q * P := by rw [hcomm]; abel
      _ = _ := by noncomm_ring
  have hgram : A * B * Aᴴ = A * B := by
    rw [hA.eq, Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc, hA2]
  have hpos := (projectionComplement_posSemidef hQ hQ2).mul_mul_conjTranspose_same A
  change (A * B * Aᴴ).PosSemidef at hpos
  rw [hgram] at hpos
  convert hpos using 1
  change P * Q - (P + Q - 1) = (1 - P) * (1 - Q)
  noncomm_ring

/-- The trace witness gives the claimed lower bound on the fidelity with
the joint passing projection. -/
theorem colorFidelity_lowerBound {P Q ρ : Matrix I I ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hcomm : P * Q = Q * P) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 / 2 - (twoColorWitness P Q * ρ).trace.re / 2 ≤ (P * Q * ρ).trace.re := by
  have hn := (Complex.nonneg_iff.mp
    (trace_mul_posSemidef_nonneg (colorIntersection_lowerBound hP hQ hP2 hQ2 hcomm) hρ)).1
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr,
    Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.one_re] at hn
  unfold twoColorWitness
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, htr,
    smul_eq_mul, smul_eq_mul, mul_one, Complex.sub_re, Complex.mul_re, Complex.add_re]
  norm_num
  linarith

/-- A stabilizer sign label in the simultaneous eigenbasis of the
three-vertex path's generators. -/
abbrev PathLabel := Fin 3 → Bool

/-- In the graph basis generator i reads the sign of label i. -/
def pathGenerator (i : Fin 3) : Matrix PathLabel PathLabel ℂ :=
  diagonal fun s => if s i then -1 else 1

/-- The projector onto the positive eigenspace of a stabilizer. -/
noncomputable def plusProjector (G : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 / 2 : ℂ) • (G + 1)

/-- The two path endpoints have negative stabilizer signs, and the
middle vertex has a positive sign. -/
def pathWrongLabel : PathLabel := ![true, false, true]

/-- The parity score in Algorithm 1 accepts both colors on an orthogonal
state. The first color's all-pass projector rejects that same state. -/
theorem pathParity_false_accept :
    let ρ : Matrix PathLabel PathLabel ℂ := Matrix.single pathWrongLabel pathWrongLabel 1
    let G : Matrix PathLabel PathLabel ℂ := Matrix.single (fun _ => false) (fun _ => false) 1
    (plusProjector (pathGenerator 0 * pathGenerator 2) * ρ).trace = 1 ∧
    (plusProjector (pathGenerator 1) * ρ).trace = 1 ∧
    (plusProjector (pathGenerator 0) * plusProjector (pathGenerator 2) * ρ).trace = 0 ∧
    (G * ρ).trace = 0 := by
  have hne : (fun _ : Fin 3 => false) ≠ pathWrongLabel := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    simp [pathWrongLabel] at h0
  have hplus (i : Fin 3) : plusProjector (pathGenerator i) =
      diagonal (fun s : PathLabel => if s i then (0 : ℂ) else 1) := by
    ext s t
    by_cases h : s = t
    · subst t
      by_cases hs : s i <;> norm_num [hs, plusProjector, pathGenerator]
    · simp [plusProjector, pathGenerator, h]
  simp only [Matrix.trace_mul_single, hplus, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.single_apply, ite_eq_right hne, and_self]
  norm_num [plusProjector, pathGenerator, Matrix.diagonal_mul_diagonal, pathWrongLabel]

end QatlibQuantumEntanglement.Papers.BlindGraph23
