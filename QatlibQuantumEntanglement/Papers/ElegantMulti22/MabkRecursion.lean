module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The MABK recursion and its deterministic bound

ArXiv:2202.06908v1, §II Eq. (2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ElegantMulti22

/-- The two recursive branches, corresponding to the MABK functional and
its globally exchanged measurement version. -/
noncomputable def step (a a' : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 * (a + a') + v.2 * (a - a')) / 2,
    (v.2 * (a + a') + v.1 * (a' - a)) / 2)

/-- Encode the pair of real recursive components in one complex number. -/
noncomputable def complexValue (v : ℝ × ℝ) : ℂ :=
  (v.1 : ℂ) + (v.2 : ℂ) * Complex.I

/-- Adding one site multiplies the complex form by the site's complex
measurement pair and the coefficient in (2). -/
theorem complex_step (a a' : ℝ) (v : ℝ × ℝ) :
    complexValue (step a a' v) =
      ((1 - Complex.I) / 2) * ((a : ℂ) + (a' : ℂ) * Complex.I) * complexValue v := by
  apply Complex.ext
  · simp [step, complexValue, Complex.mul_re, Complex.mul_im]
    ring
  · simp [step, complexValue, Complex.mul_re, Complex.mul_im]
    ring

/-- Both initial one-party settings and all recursively added settings
can be evaluated directly on a list of deterministic outcomes. -/
noncomputable def deterministic : List (Bool × Bool) → ℝ × ℝ
  | [] => (1,1)
  | b :: rest => step (if b.1 then 1 else -1) (if b.2 then 1 else -1) (deterministic rest)

private theorem step_abs (a b : Bool) (u v : ℝ) (hu : |u| = 1) (hv : |v| = 1) :
    let w := step (if a then 1 else -1) (if b then 1 else -1) (u,v)
    |w.1| = 1 ∧ |w.2| = 1 := by
  cases a <;> cases b <;> norm_num [step] <;> ring_nf <;> simp [hu, hv]

/-- For every number of sites both deterministic components have magnitude one. -/
theorem deterministic_abs (sites : List (Bool × Bool)) :
    |(deterministic sites).1| = 1 ∧ |(deterministic sites).2| = 1 := by
  induction sites with
  | nil => norm_num [deterministic]
  | cons head sites ih =>
    exact step_abs head.1 head.2 _ _ ih.1 ih.2

/-- The local upper bound one is attained for every number of sites. -/
theorem deterministic_attains (n : ℕ) :
    (deterministic (List.replicate n (true, true))).1 = 1 := by
  induction n with
  | zero => norm_num [deterministic]
  | succ n ih =>
    simp [List.replicate_succ, deterministic, step]
    linarith only [ih]

end QatlibQuantumEntanglement.Papers.ElegantMulti22
