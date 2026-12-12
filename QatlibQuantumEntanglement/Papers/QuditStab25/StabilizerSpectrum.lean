module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The qudit stabilizer generator witness in its eigenbasis

Szczepaniak, Makuta and Augusiak, arXiv:2508.13734v2,
Lemma 1, Theorem 2 and Eqs. (26)–(33).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuditStab25

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- The smallest nonzero cosine gap between stabilizer eigenphases. -/
noncomputable def phaseGap (d : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi / d)

/-- The first nonzero stabilizer phase has a positive cosine gap. -/
theorem phaseGap_pos {d : ℕ} (hd : 2 ≤ d) : 0 < phaseGap d := by
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  rw [phaseGap, sub_pos, ← Real.cos_zero]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
  · rw [div_le_iff₀ hd₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd₂) Real.pi_pos.le]
  · positivity

/-- A nontrivial discrete phase cannot have real part greater than
that of the first nontrivial phase. -/
theorem cos_phase_le_first {d : ℕ} [NeZero d] (hd : 2 ≤ d) (k : Fin d) (hk : k ≠ 0) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / d) ≤ Real.cos (2 * Real.pi / d) := by
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have hk₁ : (1 : ℝ) ≤ k.val := by
    have : 1 ≤ k.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun hz => hk (Fin.ext hz)))
    exact_mod_cast this
  have hk_d : (k.val : ℝ) + 1 ≤ d := by
    have : k.val + 1 ≤ d := k.isLt
    exact_mod_cast this
  let t := 2 * Real.pi / (d : ℝ)
  let x := 2 * Real.pi * (k.val : ℝ) / d
  have ht : 0 ≤ t := by positivity
  have hl : t ≤ x := by
    apply (div_le_div_iff_of_pos_right hd₀).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) Real.pi_pos.le]
  have hu : t ≤ 2 * Real.pi - x := by
    have he : (2 * Real.pi - x) * d = 2 * Real.pi * (d : ℝ) - 2 * Real.pi * (k.val : ℝ) := by
      dsimp only [x]
      field_simp
    apply (div_le_iff₀ hd₀).mpr
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk_d) Real.pi_pos.le]
  change Real.cos x ≤ Real.cos t
  by_cases hle : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht hle hl
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith) hu

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The generator witness in the joint stabilizer eigenbasis. Each
entry is the eigenvalue from Eq. (31) before the projector subtraction. -/
noncomputable def generatorWitness (d : ℕ) :
    Matrix (J → Fin d) (J → Fin d) ℂ :=
  diagonal fun q => (↑((Fintype.card J : ℝ) - (1 - (d : ℝ)⁻¹) * phaseGap d -
    ∑ j, Real.cos (2 * Real.pi * ((q j).val : ℝ) / d)) : ℂ)

/-- The rank-one graph-projector witness in the same basis, whose target
is the common zero phase label. -/
noncomputable def projectorWitness (d : ℕ) [NeZero d] :
    Matrix (J → Fin d) (J → Fin d) ℂ :=
  diagonal fun q => (↑((d : ℝ)⁻¹ - if q = 0 then 1 else 0) : ℂ)

/-- The estimator in Eq. (26) dominates the projector witness with
the exact phase gap in the joint eigenbasis. -/
theorem generatorWitness_dominates {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (generatorWitness (J := J) d - (phaseGap d : ℂ) • projectorWitness (J := J) d).PosSemidef := by
  classical
  let g := phaseGap d
  let N : ℝ := Fintype.card J
  let witnessEnergy (q : J → Fin d) := ∑ j, Real.cos (2 * Real.pi * ((q j).val : ℝ) / d)
  have hform : generatorWitness (J := J) d - (g : ℂ) • projectorWitness (J := J) d =
      diagonal (fun q : J → Fin d => (↑(N - witnessEnergy q - if q = 0 then 0 else g) : ℂ)) := by
    ext q r
    by_cases heq : q = r
    · subst r
      simp only [generatorWitness, projectorWitness, Matrix.sub_apply, diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      by_cases hz : q = 0 <;> simp [hz, N, witnessEnergy, g] <;> ring
    · simp [generatorWitness, projectorWitness, heq]
  rw [hform]
  apply Matrix.PosSemidef.diagonal
  intro q
  apply Complex.zero_le_real.mpr
  by_cases hq : q = 0
  · subst q
    simp [witnessEnergy, N]
  · have hex : ∃ j, q j ≠ 0 := by
      by_contra! h
      exact hq (funext h)
    obtain ⟨j, hj⟩ := hex
    have hcos := cos_phase_le_first hd (q j) hj
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset J))
      (f := fun j => Real.cos (2 * Real.pi * ((q j).val : ℝ) / d))
      (Finset.mem_univ j)
    have hother : ∑ a ∈ (Finset.univ : Finset J).erase j,
        Real.cos (2 * Real.pi * ((q a).val : ℝ) / d) ≤ N - 1 := by
      calc
        _ ≤ ∑ _a ∈ (Finset.univ : Finset J).erase j, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Real.cos_le_one _
        _ = _ := by
          rw [Finset.sum_const, nsmul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨j⟩)]
          norm_num [N]
    simp only [ite_eq_right hq]
    change 0 ≤ N - witnessEnergy q - (1 - Real.cos (2 * Real.pi / d))
    dsimp only [witnessEnergy]
    linarith

/-- The generator witness has a negative score on the joint target
eigenstate, with the constant from Eq. (26). -/
theorem generatorWitness_target_negative {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (generatorWitness (J := J) d * Matrix.single 0 0 1).trace.re =
      -(1 - (d : ℝ)⁻¹) * phaseGap d ∧
    (generatorWitness (J := J) d * Matrix.single 0 0 1).trace.re < 0 := by
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoeff : 0 < 1 - (d : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  have heq : (generatorWitness (J := J) d * Matrix.single 0 0 1).trace.re =
      -(1 - (d : ℝ)⁻¹) * phaseGap d := by
    simp [Matrix.trace_mul_single, generatorWitness]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcoeff) (phaseGap_pos hd)

/-- Lemma 1. Operator domination transfers a separable trace bound
from the projector witness to an experimentally accessible operator. -/
theorem witness_nonnegative_of_domination {I : Type*} [Fintype I]
    (W Wf ρ : Matrix I I ℂ) (α : ℝ) (hα : 0 ≤ α) (hρ : ρ.PosSemidef)
    (hdom : (W - (α : ℂ) • Wf).PosSemidef) (hf : 0 ≤ (Wf * ρ).trace.re) :
    0 ≤ (W * ρ).trace.re := by
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hdom hρ)).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h
  linarith [mul_nonneg hα hf]

end QatlibQuantumEntanglement.Papers.QuditStab25
