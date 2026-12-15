module

public import QatlibQuantumEntanglement.Papers.AugBloch23.AugmentedCorrelation
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Heisenberg–Weyl correlations in local dimension two

Chang, Cui, Zhang and Fei, arXiv:2002.00164v1, Eqs. (2)–(11) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeylSep20

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open QatlibQuantumEntanglement.Papers.AugBloch23
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open scoped Kronecker ComplexOrder

/-- The two-dimensional displacement operators, with phase `-i` at
the simultaneous nontrivial shift and clock index. -/
def qubitDisplacement (l m : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if l = 1 ∧ m = 1 then -Complex.I else 1) • (pauliZ ^ l.val * pauliX ^ m.val)

/-- Eq. (4) with x = (1+i)/2. -/
noncomputable def qubitWeylObservable (l m : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let x : ℂ := (1 + Complex.I) / 2
  x • qubitDisplacement l m + star x • (qubitDisplacement l m)ᴴ

/-- The four qubit Weyl observables are identity and the Pauli operators. -/
theorem qubitWeyl_eq_pauli :
    qubitWeylObservable 0 0 = 1 ∧ qubitWeylObservable 0 1 = pauliX ∧
      qubitWeylObservable 1 0 = pauliZ ∧ qubitWeylObservable 1 1 = pauliY := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [qubitWeylObservable, qubitDisplacement, pauliX, pauliY, pauliZ, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.I_sq] <;> ring

/-- The nonidentity part of the two-dimensional Weyl observable basis. -/
noncomputable def qubitWeylBasis (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![qubitWeylObservable 0 1, qubitWeylObservable 1 0, qubitWeylObservable 1 1] i

/-- The Gram identities used in the two-dimensional case of Eq. (5). -/
theorem qubitWeyl_gram (i j : Fin 3) :
    (qubitWeylBasis i * qubitWeylBasis j).trace.re = if i = j then 2 else 0 := by
  obtain ⟨_, hx, hz, hy⟩ := qubitWeyl_eq_pauli
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitWeylBasis, hx, hz, hy, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private theorem qubitWeyl_hermitian (i : Fin 3) : (qubitWeylBasis i).IsHermitian := by
  obtain ⟨_, hx, hz, hy⟩ := qubitWeyl_eq_pauli
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [qubitWeylBasis, hx, hz, hy, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

/-- The actual Weyl trace coefficients reconstruct each trace-one
Hermitian matrix in the two-dimensional case of Eq. (6). -/
theorem qubitWeyl_expansion (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • (1 + ∑ i, ((ρ * qubitWeylBasis i).trace.re : ℂ) • qubitWeylBasis i) := by
  obtain ⟨_, hx, hz, hy⟩ := qubitWeyl_eq_pauli
  have hm (i j : Fin 2) : (star (ρ j i) : ℂ) = ρ i j :=
    congrFun (congrFun hρ.eq i) j
  have hdiag (i : Fin 2) : (ρ i i).im = 0 := by
    have hi := congrArg Complex.im (hm i i)
    simp at hi
    linarith
  have hjoint := congrArg Complex.re (hm 0 1)
  have him := congrArg Complex.im (hm 0 1)
  have ht := congrArg Complex.re htr
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  simp at hjoint him
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [qubitWeylBasis, hx, hy, hz, pauliX, pauliY, pauliZ, Fin.sum_univ_succ,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, hdiag] <;>
    linarith

/-- The local Weyl coefficients of a positive trace-one qubit state
have Euclidean squared radius at most one. -/
theorem qubitWeyl_radius (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    coefficientNorm (fun i => (ρ * qubitWeylBasis i).trace) ^ 2 ≤ 1 := by
  have hcoord i : (((ρ * qubitWeylBasis i).trace.re : ℂ)) = (ρ * qubitWeylBasis i).trace := by
    apply Complex.conj_eq_iff_re.mp
    change star ((ρ * qubitWeylBasis i).trace) = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.isHermitian.eq,
      (qubitWeyl_hermitian i).eq, Matrix.trace_mul_comm]
  have hr := blochCoefficients_sq_le ρ hρ htr qubitWeylBasis (fun i => (ρ * qubitWeylBasis i).trace.re)
    (by simpa using qubitWeyl_expansion ρ hρ.isHermitian htr)
    (fun i => by simp [hcoord i])
  have hd : (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2 = 1 := by
    norm_num
  rw [hd] at hr
  rw [coefficientNorm_sq]
  have hsum : (∑ i, Complex.normSq ((ρ * qubitWeylBasis i).trace)) =
      ∑ i, (ρ * qubitWeylBasis i).trace.re ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => rw [← hcoord i, Complex.normSq_ofReal, ← pow_two]
  rw [hsum]
  exact hr

/-- Theorem 1 specialized to the constructed Weyl observables in local
dimension two, for finite mixtures of positive trace-one products. -/
theorem qubitWeyl_separable_bound {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (α : U → ℂ) (β : V → ℂ) (p : S → ℝ)
    (X Y : S → Matrix (Fin 2) (Fin 2) ℂ)
    (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (hX : ∀ s, (X s).trace = 1) (hY : ∀ s, (Y s).trace = 1)
    (hP : ∀ s, (X s).PosSemidef) (hQ : ∀ s, (Y s).PosSemidef) :
    (augmentedBloch α β qubitWeylBasis qubitWeylBasis
      (∑ s, (p s : ℂ) • (X s ⊗ₖ Y s))).traceNorm ≤
        Real.sqrt (coefficientNorm α ^ 2 + 1) * Real.sqrt (coefficientNorm β ^ 2 + 1) := by
  have hdim : (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) / 2 = 1 := by
    norm_num
  simpa only [hdim] using augmentedBloch_separable_bound α β qubitWeylBasis qubitWeylBasis
    p X Y hp ht hX hY
    (fun s => by simpa only [hdim] using qubitWeyl_radius (X s) (hP s) (hX s))
    (fun s => by simpa only [hdim] using qubitWeyl_radius (Y s) (hQ s) (hY s))

end QatlibQuantumEntanglement.Papers.WeylSep20
