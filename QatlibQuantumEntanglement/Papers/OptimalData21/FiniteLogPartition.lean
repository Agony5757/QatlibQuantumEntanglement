module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Covariance of a finite log partition along a coupling direction

Frérot and Roscilde, arXiv:2101.02038v3, Eqs. (2)–(3) and the
gradient and Hessian of the statistical inference objective.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OptimalData21

variable {S : Type*} [Fintype S]

/-- The raw weighted moments of a finite observable along one line in the couplings. -/
noncomputable def rawMoment (energy observable : S → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ s, observable s ^ k * Real.exp (energy s + t * observable s)

/-- The finite directional log partition appearing in the objective. -/
noncomputable def logPartition (energy observable : S → ℝ) (t : ℝ) : ℝ :=
  Real.log (rawMoment energy observable 0 t)

/-- Differentiating any raw moment adds one observable factor. -/
theorem hasDerivAt_rawMoment (energy observable : S → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (rawMoment energy observable k) (rawMoment energy observable (k + 1) t) t := by
  unfold rawMoment
  apply HasDerivAt.fun_sum
  intro i _
  have hi := ((((hasDerivAt_id t).mul_const (observable i)).const_add (energy i)).exp).const_mul
    (observable i ^ k)
  convert hi using 1
  · rfl
  · simp only [id_eq, one_mul, pow_succ]
    ring

private theorem partition_pos [Nonempty S] (energy observable : S → ℝ) (t : ℝ) :
    0 < rawMoment energy observable 0 t := by
  unfold rawMoment
  simp only [pow_zero, one_mul]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The gradient on the coupling line is the Gibbs mean of the observable. -/
theorem hasDerivAt_logPartition [Nonempty S] (energy observable : S → ℝ) (t : ℝ) :
    HasDerivAt (logPartition energy observable)
      (rawMoment energy observable 1 t / rawMoment energy observable 0 t) t :=
  (hasDerivAt_rawMoment energy observable 0 t).log (partition_pos energy observable t).ne'

/-- The second directional derivative is the Gibbs variance. -/
theorem hasDerivAt_logPartition_gradient [Nonempty S] (energy observable : S → ℝ) (t : ℝ) :
    HasDerivAt (deriv (logPartition energy observable))
      (rawMoment energy observable 2 t / rawMoment energy observable 0 t -
        (rawMoment energy observable 1 t / rawMoment energy observable 0 t) ^ 2) t := by
  have hgrad : deriv (logPartition energy observable) = fun z =>
      rawMoment energy observable 1 z / rawMoment energy observable 0 z :=
    funext fun z => (hasDerivAt_logPartition energy observable z).deriv
  rw [hgrad]
  have hq := (hasDerivAt_rawMoment energy observable 1 t).div
    (hasDerivAt_rawMoment energy observable 0 t) (partition_pos energy observable t).ne'
  convert hq using 1
  field_simp [(partition_pos energy observable t).ne']

/-- Nonnegativity of the Hessian on the chosen coupling direction follows
from the exact finite covariance formula. -/
theorem logPartition_second_deriv_nonneg [Nonempty S] (energy observable : S → ℝ) (t : ℝ) :
    0 ≤ deriv (deriv (logPartition energy observable)) t := by
  let w (i : S) := Real.exp (energy i + t * observable i)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => observable i * w i) (f := w) (g := fun i => observable i ^ 2 * w i)
    (fun i _ => (Real.exp_pos _).le)
    (fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (fun i _ => le_of_eq (by ring))
  have hcs : rawMoment energy observable 1 t ^ 2 ≤
      rawMoment energy observable 0 t * rawMoment energy observable 2 t := by
    simpa only [rawMoment, pow_zero, pow_one, one_mul, w] using h
  rw [(hasDerivAt_logPartition_gradient energy observable t).deriv]
  let Z := rawMoment energy observable 0 t
  have hZ : 0 < Z := partition_pos energy observable t
  change 0 ≤ rawMoment energy observable 2 t / Z - (rawMoment energy observable 1 t / Z) ^ 2
  apply sub_nonneg.mpr
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hZ) hZ]
  have hle := mul_le_mul_of_nonneg_right hcs hZ.le
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hle

/-- The source inference objective is convex along every finite
coupling line, including after subtraction of the linear data term. -/
theorem finite_inference_cost_convex [Nonempty S] (energy observable : S → ℝ) (data : ℝ) :
    ConvexOn ℝ Set.univ (fun t => logPartition energy observable t - t * data) := by
  have hc : ConvexOn ℝ Set.univ (logPartition energy observable) := by
    apply convexOn_of_deriv2_nonneg' convex_univ
    · exact fun t _ => (hasDerivAt_logPartition energy observable t).differentiableAt.differentiableWithinAt
    · exact fun t _ => (hasDerivAt_logPartition_gradient energy observable t).differentiableAt.differentiableWithinAt
    · exact fun t _ => logPartition_second_deriv_nonneg energy observable t
  have hlinear : ConcaveOn ℝ Set.univ (fun t : ℝ => t * data) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  exact hc.sub hlinear

end QatlibQuantumEntanglement.Papers.OptimalData21
