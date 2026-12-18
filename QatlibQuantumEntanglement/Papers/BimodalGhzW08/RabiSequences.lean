module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bimodal-cavity generation of GHZ and W states: Rabi and Ramsey sequences

ArXiv:0802.1906v3, Eqs. (6)–(13), (16)–(18), (20)–(26) and (41). The Rabi rotation as an
orthogonal map, the atom–cavity states (8)–(13) of the four-partite GHZ scheme, the
two-atom W-type state (17), the `N`-partite W weight recursion, the Bell signal (25) and the
probe probabilities (26), (41) are proved exactly as finite amplitude identities. The
photonic-phase bookkeeping, the detection circuits of Figs. 5–7 and the experimental limits
remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BimodalGhzW08

/-! ### Rabi rotation and Ramsey pulse -/

/-- Resonant Rabi rotation of Eqs. (6a)–(6b) on `span{|e,0⟩, |g,1⟩}` with `c = cos(Ωt/2)`,
`s = sin(Ωt/2)`: the atom–cavity amplitude map (atom `0 = g`, `1 = e`). -/
def rabiMap (c s : ℝ) (f : Fin 2 → Fin 2 → ℂ) (a c₁ : Fin 2) : ℂ :=
  if c₁ = 0 then (if a = 1 then c * f 1 0 - s * f 0 1 else f 0 0)
  else (if a = 0 then s * f 1 0 + c * f 0 1 else f 1 1)

/-- The `σ_z` gate: both `|e,0⟩` and `|g,1⟩` change sign. -/
def sigmaZGate (f : Fin 2 → Fin 2 → ℂ) (a c₁ : Fin 2) : ℂ :=
  if (a = 1 ∧ c₁ = 0) ∨ (a = 0 ∧ c₁ = 1) then -f a c₁ else f a c₁

/-- For the rotation angle `2π` the Rabi map is the `σ_z` gate. -/
theorem rabiMap_twoPi (f : Fin 2 → Fin 2 → ℂ) (a c₁ : Fin 2) :
    rabiMap (Real.cos Real.pi) (Real.sin Real.pi) f a c₁ = sigmaZGate f a c₁ := by
  unfold rabiMap sigmaZGate
  rw [Real.cos_pi, Real.sin_pi]
  fin_cases a <;> fin_cases c₁ <;> simp

/-- The Rabi rotation matrix `[[c, s], [−s, c]]` is orthogonal when `c² + s² = 1`. -/
noncomputable def rabiMatrix (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then c else s) else (if j = 0 then -s else c)

theorem rabiMatrix_orthogonal {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Matrix.transpose (rabiMatrix c s) * rabiMatrix c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rabiMatrix, Fin.sum_univ_two, Matrix.transpose_apply] <;> nlinarith

theorem sqrt_two_complex_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

theorem sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem inv_sqrt_two_sq_c : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt_two_sq_c]
  norm_num

theorem sqrt_two_mul_c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← pow_two, sqrt_two_sq_c]

/-- `1/(√2·√2) = 1/2` written for the inverse–division form left by `simp`. -/
theorem inv_sqrt_two_div_sqrt_two_c : (Real.sqrt 2 : ℂ)⁻¹ / Real.sqrt 2 = 1 / 2 := by
  rw [div_eq_mul_inv, ← pow_two, inv_pow, sqrt_two_sq_c, one_div]

/-- Ramsey pulse of Eqs. (9), (12): `|g⟩ ↦ (|i⟩+|g⟩)/√2`, `|i⟩ ↦ (|i⟩−|g⟩)/√2`, acting on the
atom of a one-atom–two-mode state. -/
noncomputable def ramseyMap (f : Fin 2 → Fin 2 → Fin 2 → ℂ) (a c₁ c₂ : Fin 2) : ℂ :=
  (if a = 0 then f 0 c₁ c₂ - f 1 c₁ c₂ else f 0 c₁ c₂ + f 1 c₁ c₂) / Real.sqrt 2

/-- The `σ_z` gate on the atom–`C₁` pair of a one-atom–two-mode state. -/
def sigmaZMap (f : Fin 2 → Fin 2 → Fin 2 → ℂ) (a c₁ c₂ : Fin 2) : ℂ :=
  if (a = 1 ∧ c₁ = 0) ∨ (a = 0 ∧ c₁ = 1) then -f a c₁ c₂ else f a c₁ c₂

/-! ### Atom–cavity states of the GHZ scheme -/

/-- Cavity state (8): `(z|0,1̄⟩ + |1,0̄⟩)/√2` with `z = i e^{iδπ/Ω}`, carried by a ground atom. -/
noncomputable def psi1 (z : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a c₁ c₂ => if a = 0 ∧ c₁ = 0 ∧ c₂ = 1 then z / Real.sqrt 2
    else if a = 0 ∧ c₁ = 1 ∧ c₂ = 0 then 1 / Real.sqrt 2 else 0

/-- Atom–cavity state (10): `(z|(g+i),0,1̄⟩ − |(g−i),1,0̄⟩)/2`. -/
noncomputable def psi3 (z : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a c₁ c₂ => if c₁ = 0 ∧ c₂ = 1 then z / 2
    else if c₁ = 1 ∧ c₂ = 0 then (if a = 0 then -1 else 1) / 2 else 0

/-- Atom–cavity state (11): `(z|i,0,1̄⟩ − |g,1,0̄⟩)/√2`. -/
noncomputable def psi4 (z : ℂ) : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a c₁ c₂ => if a = 1 ∧ c₁ = 0 ∧ c₂ = 1 then z / Real.sqrt 2
    else if a = 0 ∧ c₁ = 1 ∧ c₂ = 0 then -1 / Real.sqrt 2 else 0

/-- In the GHZ scheme the atoms carry `{|g⟩,|i⟩}` and the `2π` Rabi rotation acts as the `σ_z`
gate on `(g, C₁)`: only `|g,1⟩` changes sign while `|i⟩` is untouched. -/
def sigmaZGateGI (f : Fin 2 → Fin 2 → Fin 2 → ℂ) (a c₁ c₂ : Fin 2) : ℂ :=
  if a = 0 ∧ c₁ = 1 then -f a c₁ c₂ else f a c₁ c₂

/-- A `π/2` Ramsey pulse, the `σ_z` gate and the pulse (12) carry (8) to (10). -/
theorem sigmaZ_ramsey_psi1 (z : ℂ) (a c₁ c₂ : Fin 2) :
    sigmaZGateGI (ramseyMap (psi1 z)) a c₁ c₂ = psi3 z a c₁ c₂ := by
  unfold sigmaZGateGI ramseyMap psi1 psi3
  fin_cases a <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [div_div, sqrt_two_mul_c, inv_sqrt_two_div_sqrt_two_c]; ring

/-- The pulse (12) carries (10) to (11). -/
theorem ramsey_psi3 (z : ℂ) (a c₁ c₂ : Fin 2) :
    ramseyMap (psi3 z) a c₁ c₂ = psi4 z a c₁ c₂ := by
  unfold ramseyMap psi3 psi4
  fin_cases a <;> fin_cases c₁ <;> fin_cases c₂ <;> simp <;> ring

/-- Two-atom state (11) extended by a ground second atom. -/
noncomputable def psi11 (z : ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a₁ a₂ c₁ c₂ => if a₂ = 0 then psi4 z a₁ c₁ c₂ else 0

/-- Two-atom state (13): `(z|i₁,i₂,0,1̄⟩ + |g₁,g₂,1,0̄⟩)/√2`. -/
noncomputable def psi13 (z : ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a₁ a₂ c₁ c₂ => if a₁ = 1 ∧ a₂ = 1 ∧ c₁ = 0 ∧ c₂ = 1 then z / Real.sqrt 2
    else if a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 1 ∧ c₂ = 0 then 1 / Real.sqrt 2 else 0

/-- Ramsey pulse on the second atom. -/
noncomputable def ramseyMap2 (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (a₁ a₂ c₁ c₂ : Fin 2) : ℂ :=
  (if a₂ = 0 then f a₁ 0 c₁ c₂ - f a₁ 1 c₁ c₂ else f a₁ 0 c₁ c₂ + f a₁ 1 c₁ c₂) / Real.sqrt 2

/-- `σ_z` gate on the pair `(g₂, C₁)` driven by the second atom. -/
def sigmaZMap2 (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (a₁ a₂ c₁ c₂ : Fin 2) : ℂ :=
  if a₂ = 0 ∧ c₁ = 1 then -f a₁ a₂ c₁ c₂ else f a₁ a₂ c₁ c₂

/-- Free phase `w = e^{iδt}` accumulated by a `C₂` photon while the second atom interacts with `C₁`. -/
def c2Phase2 (w : ℂ) (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (a₁ a₂ c₁ c₂ : Fin 2) : ℂ :=
  if c₂ = 1 then w * f a₁ a₂ c₁ c₂ else f a₁ a₂ c₁ c₂

/-- The same three steps on the second atom carry (11) to (13), with the cavity phase `z·w`. -/
theorem secondAtom_psi11_to_psi13 (z w : ℂ) (a₁ a₂ c₁ c₂ : Fin 2) :
    ramseyMap2 (sigmaZMap2 (c2Phase2 w (ramseyMap2 (psi11 z)))) a₁ a₂ c₁ c₂ =
      psi13 (z * w) a₁ a₂ c₁ c₂ := by
  unfold ramseyMap2 sigmaZMap2 c2Phase2 psi11 psi13 psi4
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    simp [div_div, sqrt_two_mul_c] <;> ring

/-! ### W-type states -/

/-- Cavity state (16): `(z₁|0,1̄⟩ + z₂|1,0̄⟩)/2` with `z₁ = i e^{iδπ/Ω}`, `z₂ = √3`. -/
noncomputable def phi1 (z₁ z₂ : ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a₁ a₂ c₁ c₂ => if a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 0 ∧ c₂ = 1 then z₁ / 2
    else if a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 1 ∧ c₂ = 0 then z₂ / 2 else 0

/-- Rabi rotation of the first atom on mode `C₁` (Eqs. (6a)–(6b)) with complex coefficients. -/
def rabiA1 (c s : ℂ) (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (a₁ a₂ c₁ c₂ : Fin 2) : ℂ :=
  if c₁ = 0 then
    (if a₁ = 1 then c * f 1 a₂ 0 c₂ - s * f 0 a₂ 1 c₂ else f 0 a₂ 0 c₂)
  else
    (if a₁ = 0 then s * f 1 a₂ 0 c₂ + c * f 0 a₂ 1 c₂ else f 1 a₂ 1 c₂)

/-- Rabi rotation of the second atom on mode `C₁` with complex coefficients. -/
def rabiA2 (c s : ℂ) (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (a₁ a₂ c₁ c₂ : Fin 2) : ℂ :=
  if c₁ = 0 then
    (if a₂ = 1 then c * f a₁ 1 0 c₂ - s * f a₁ 0 1 c₂ else f a₁ 0 0 c₂)
  else
    (if a₂ = 0 then s * f a₁ 1 0 c₂ + c * f a₁ 0 1 c₂ else f a₁ 1 1 c₂)

/-- The four-party W-type state (17): `(z₁|g,g,0,1̄⟩ + |g,g,1,0̄⟩ − |g,e,0,0̄⟩ − |e,g,0,0̄⟩)/2`. -/
noncomputable def phi3 (z₁ : ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a₁ a₂ c₁ c₂ => if a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 0 ∧ c₂ = 1 then z₁ / 2
    else if a₁ = 0 ∧ a₂ = 0 ∧ c₁ = 1 ∧ c₂ = 0 then 1 / 2
    else if a₁ = 0 ∧ a₂ = 1 ∧ c₁ = 0 ∧ c₂ = 0 then -1 / 2
    else if a₁ = 1 ∧ a₂ = 0 ∧ c₁ = 0 ∧ c₂ = 0 then -1 / 2 else 0

/-- Angle identities for the W scheme: with `c₂ = √(2/3) = √2/√3`, `s₂ = 1/√3`,
`c₃ = s₃ = 1/√2` and `z₂ = √3` the successive coefficients are `1/√2, −1/2, −1/2`. -/
theorem sqrt_two_thirds_mul_sqrt_three : Real.sqrt (2 / 3) * Real.sqrt 3 = Real.sqrt 2 := by
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 / 3 by norm_num),
    show (2 / 3 : ℝ) * 3 = 2 from by ring]

theorem one_div_sqrt_two_mul : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 :=
  one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

theorem one_div_sqrt_three_mul : (1 / Real.sqrt 3 : ℝ) * Real.sqrt 3 = 1 :=
  one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

theorem one_div_sqrt_two_eq : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num))), div_mul_eq_mul_div,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt_three_complex_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

/-- The identity `√(2/3)·√3 = √2` over `ℂ`. -/
theorem sqrt_two_thirds_mul_sqrt_three_c :
    ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, sqrt_two_thirds_mul_sqrt_three]

theorem one_div_sqrt_two_eq_c : 1 / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
  rw [div_eq_iff sqrt_two_complex_ne_zero, div_mul_eq_mul_div, sqrt_two_mul_c]
  norm_num

/-- Angle identities for the W scheme: with `c₂ = √(2/3)`, `s₂ = 1/√3`, `c₃ = s₃ = 1/√2`
and `z₂ = √3` the successive coefficients are `1/√2, 1/2, 1/2`. -/
theorem wAngle_identities :
    (Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = 1 / Real.sqrt 2) ∧
      (1 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 / 2) ∧
      (1 / Real.sqrt 2 * (Real.sqrt (2 / 3) * (Real.sqrt 3 / 2)) = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc, sqrt_two_thirds_mul_sqrt_three, one_div_sqrt_two_eq]
  · rw [← mul_div_assoc, one_div_sqrt_three_mul]
  · rw [← mul_div_assoc, sqrt_two_thirds_mul_sqrt_three, ← mul_div_assoc, one_div_sqrt_two_mul]

/-- With `Ωt₂ = 2 arccos√(2/3)` and `Ωt₃ = π/2`, the two Rabi rotations carry (16) to (17):
the coefficients are `1/2, 1/2, −1/2, −1/2`. The angle arithmetic is isolated in
`wAngle_identities`. -/
theorem rabiA1_rabiA2_phi1 (z₁ c₂ s₂ c₃ s₃ z₂ : ℂ)
    (h1 : c₂ * (z₂ / 2) = 1 / Real.sqrt 2)
    (h2 : s₂ * (z₂ / 2) = 1 / 2)
    (h3 : c₃ * (c₂ * (z₂ / 2)) = 1 / 2)
    (h4 : s₃ * (c₂ * (z₂ / 2)) = 1 / 2) (a₁ a₂ c₁ c₂' : Fin 2) :
    rabiA2 c₃ s₃ (rabiA1 c₂ s₂ (phi1 z₁ z₂)) a₁ a₂ c₁ c₂' =
        phi3 z₁ a₁ a₂ c₁ c₂' := by
  have h3' : c₃ * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← h1]
    exact h3
  have h4' : s₃ * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [← h1]
    exact h4
  rw [one_div] at h3' h4'
  unfold rabiA1 rabiA2 phi1 phi3
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases c₁ <;> fin_cases c₂' <;>
    simp [h1, h2, h3', h4'] <;> ring

/-- The identities of `wAngle_identities` hold for the printed angles, so the printed
coefficients `(√(2/3), 1/√3, 1/√2, 1/√2, √3)` realize the abstract hypothesis of
`rabiA1_rabiA2_phi1`. -/
theorem rabiA1_rabiA2_phi1_printed (z₁ : ℂ) (a₁ a₂ c₁ c₂' : Fin 2) :
    rabiA2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)
      (rabiA1 (Real.sqrt (2 / 3)) (1 / Real.sqrt 3) (phi1 z₁ (Real.sqrt 3))) a₁ a₂ c₁ c₂' =
        phi3 z₁ a₁ a₂ c₁ c₂' := by
  have h1c : (Real.sqrt (2 / 3) : ℂ) * ((Real.sqrt 3 : ℂ) / 2) = 1 / (Real.sqrt 2 : ℂ) := by
    rw [← mul_div_assoc, sqrt_two_thirds_mul_sqrt_three_c, one_div_sqrt_two_eq_c]
  have h2c : (1 / (Real.sqrt 3 : ℂ)) * ((Real.sqrt 3 : ℂ) / 2) = 1 / 2 := by
    rw [← mul_div_assoc, one_div_mul_cancel sqrt_three_complex_ne_zero]
  have h3c : (1 / (Real.sqrt 2 : ℂ)) * ((Real.sqrt (2 / 3) : ℂ) * ((Real.sqrt 3 : ℂ) / 2)) = 1 / 2 := by
    rw [← mul_div_assoc, sqrt_two_thirds_mul_sqrt_three_c, ← mul_div_assoc,
      one_div_mul_cancel sqrt_two_complex_ne_zero]
  exact rabiA1_rabiA2_phi1 z₁ _ _ _ _ _ h1c h2c h3c h3c a₁ a₂ c₁ c₂'

/-! ### `N`-partite W weights -/

/-- Telescoping identity for one atom: `√(u/v)·√(w/u) = √(w/v)` for `0 < u`, `0 < v`. -/
theorem sqrt_step {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u / v) * Real.sqrt (w / u) = Real.sqrt (w / v) := by
  rw [← Real.sqrt_mul (div_nonneg hu.le hv.le)]
  congr 1
  field_simp

/-- Closed form of the `C₁`-photon weight after the atoms `A₁,…,A_{n−2}`: the source weight
`√((N−1)/N)` times the `cos(Ωt_m/2) = √((N−m)/(N−m+1))` factors of Eq. (20) gives `√((N−n)/N)`. -/
theorem wChain_photonWeight (N : ℕ) {n : ℕ} (hn1 : 2 ≤ n) (hnN : n ≤ N) :
    Real.sqrt (((N - 1 : ℕ) : ℝ) / N) *
      (∏ m ∈ Finset.Icc 2 n, Real.sqrt (((N - m : ℕ) : ℝ) / ((N - m + 1 : ℕ) : ℝ))) =
        Real.sqrt (((N - n : ℕ) : ℝ) / N) := by
  induction n, hn1 using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.prod_singleton]
    have hcast : ((N - 2 + 1 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) :=
      by exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
    rw [hcast]
    exact sqrt_step (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega))) (Nat.cast_pos.mpr (by omega))
  | succ n hle ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih (by omega)]
    have hcast : ((N - (n + 1) + 1 : ℕ) : ℝ) = ((N - n : ℕ) : ℝ) :=
      by exact_mod_cast (show N - (n + 1) + 1 = N - n by omega)
    rw [hcast]
    exact sqrt_step (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega))) (Nat.cast_pos.mpr (by omega))

/-- Each atom leaves the cavity with excited-state weight `√((N−n)/N)·√(1/(N−n)) = 1/√N`. -/
theorem wChain_excitedWeight {N n : ℕ} (hn : n + 1 ≤ N) :
    Real.sqrt (((N - n : ℕ) : ℝ) / N) * Real.sqrt (1 / ((N - n : ℕ) : ℝ)) = Real.sqrt (1 / N) := by
  exact sqrt_step (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (Nat.cast_pos.mpr (by omega))

/-! ### Bell signal and probe probabilities -/

/-- `e^{iv} + e^{−iv} = 2 cos v`. -/
theorem exp_add_exp_neg (v : ℝ) :
    Complex.exp (v * Complex.I) + Complex.exp (-v * Complex.I) = 2 * Complex.cos v := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- `e^{iv} − e^{−iv} = 2i sin v`. -/
theorem exp_sub_exp_neg (v : ℝ) :
    Complex.exp (v * Complex.I) - Complex.exp (-v * Complex.I) = 2 * Complex.I * Complex.sin v := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem normSq_exp_ofReal_mul_I (u : ℝ) : Complex.normSq (Complex.exp (u * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]
  nlinarith [Real.sin_sq u]

/-- `|e^{iη} + e^{−iφ}|² = 2 + 2cos(φ+η)`. -/
theorem expSum_plus_normSq (η φ : ℝ) :
    Complex.normSq (Complex.exp (η * Complex.I) + Complex.exp (-φ * Complex.I)) =
      2 + 2 * Real.cos (φ + η) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [Real.cos_add φ η, Real.sin_sq η, Real.sin_sq φ]

/-- `|e^{iη} − e^{−iφ}|² = 2 − 2cos(φ+η)`. -/
theorem expSum_minus_normSq (η φ : ℝ) :
    Complex.normSq (Complex.exp (η * Complex.I) - Complex.exp (-φ * Complex.I)) =
      2 - 2 * Real.cos (φ + η) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [Real.cos_add φ η, Real.sin_sq η, Real.sin_sq φ]

theorem normSq_two_sqrt_two : Complex.normSq ((2 * Real.sqrt 2 : ℂ)⁻¹) = 1 / 8 := by
  have h : (2 * Real.sqrt 2 : ℂ) = ⟨2 * Real.sqrt 2, 0⟩ := by
    refine Complex.ext ?_ ?_ <;> simp
  rw [Complex.normSq_inv, h]
  simp only [Complex.normSq_apply]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 8 := by nlinarith
  rw [h8]
  norm_num

theorem normSq_inv_two : Complex.normSq ((2 : ℂ)⁻¹) = 1 / 4 := by
  rw [Complex.normSq_inv]
  norm_num [Complex.normSq_apply]

/-- Probability of Eqs. (24a)–(24d) for the Bell state (23): `P±(e₂,e₃;φ) = (1 ± cos(φ+η))/4`. -/
theorem bellProbability (η φ : ℝ) :
    Complex.normSq (-(Complex.exp (η * Complex.I) + Complex.exp (-φ * Complex.I)) * (2 * Real.sqrt 2 : ℂ)⁻¹) =
      (1 + Real.cos (φ + η)) / 4 := by
  rw [Complex.normSq_mul, Complex.normSq_neg, expSum_plus_normSq, normSq_two_sqrt_two]
  ring

/-- Bell signal (25): `I± = ±cos(φ+η)`. -/
theorem bellSignal (η φ : ℝ) :
    (1 + Real.cos (φ + η)) / 4 + (1 + Real.cos (φ + η)) / 4 -
      ((1 - Real.cos (φ + η)) / 4 + (1 - Real.cos (φ + η)) / 4) = Real.cos (φ + η) := by ring

/-- `|1 − e^{iθ}|² = 2 − 2cos θ`. -/
theorem one_sub_exp_normSq (θ : ℝ) :
    Complex.normSq (1 - Complex.exp (θ * Complex.I)) = 2 - 2 * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_one, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [Real.sin_sq θ]

/-- Probe probability (26): `P±(e;T) = (1 ∓ cos θ)/2` with `θ = δT + 4πδ/Ω`. -/
theorem probeProbability (θ : ℝ) :
    Complex.normSq ((1 - Complex.exp (θ * Complex.I)) * (2 : ℂ)⁻¹) = (1 - Real.cos θ) / 2 := by
  rw [Complex.normSq_mul, one_sub_exp_normSq, normSq_inv_two]
  ring

/-- `|1 + e^{iθ}|² = 2 + 2cos θ`. -/
theorem one_add_exp_normSq (θ : ℝ) :
    Complex.normSq (1 + Complex.exp (θ * Complex.I)) = 2 + 2 * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_one, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  nlinarith [Real.sin_sq θ]

/-- Probe probability (41): `P(e_p;T₁,T₂) = (1 + cos(δ(T₁+T₂+θ)))/2`. -/
theorem probeProbabilityW (θ : ℝ) :
    Complex.normSq ((1 + Complex.exp (θ * Complex.I)) * (2 : ℂ)⁻¹) = (1 + Real.cos θ) / 2 := by
  rw [Complex.normSq_mul, one_add_exp_normSq, normSq_inv_two]
  ring

end QatlibQuantumEntanglement.Papers.BimodalGhzW08
