module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.Positivity

/-!
# Monotonicity of the channel discrimination rank search

Zhu, He, Koßmann and Wang, arXiv:2603.12130v1, Theorems 4.1 and 4.4.
The two inequalities for each outcome in the rank-`k` feasibility
problem give positive transposed tester effects for positive rank.
Consequently the very same feasible tester is available at larger ranks.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptChanCost26

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {n : Type*}

/-- The pair of Loewner bounds for one outcome in Theorem 4.4. Here `T`
is the auxiliary effect after partial transposition, and `W` is the
corresponding effect of the injected tester. -/
def RankBounds (k : ℕ) (W T : Matrix n n ℂ) : Prop :=
  (1 - (k : ℂ)) • T ≤ W ∧ W ≤ (1 + (k : ℂ)) • T

/-- At positive rank the paired bounds themselves force positivity of the
transposed auxiliary effect. -/
theorem posSemidef_of_rankBounds {k : ℕ} (hk : 0 < k) {W T : Matrix n n ℂ}
    (h : RankBounds k W T) : T.PosSemidef := by
  have hscale : (((2 * (k : ℂ)) : ℂ) • T).PosSemidef := by
    have hsum := (Matrix.le_iff.mp h.2).add (Matrix.le_iff.mp h.1)
    convert hsum using 1
    module
  have hpos : 0 < 2 * (k : ℝ) := by positivity
  have hc : 0 ≤ ((2 * (k : ℂ))⁻¹ : ℂ) := by
    apply inv_nonneg.mpr
    exact_mod_cast hpos.le
  have hne : (2 * (k : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hscaled := hscale.smul hc
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hscaled

/-- Both bounds are retained when the admissible Schmidt rank is increased. -/
theorem rankBounds_mono {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) {W T : Matrix n n ℂ}
    (h : RankBounds k W T) : RankBounds l W T := by
  have hT := posSemidef_of_rankBounds hk h
  have hscalar : 0 ≤ (l : ℂ) - (k : ℂ) := by
    exact_mod_cast (sub_nonneg.mpr (Nat.cast_le.mpr hkl) : 0 ≤ (l : ℝ) - (k : ℝ))
  have hdelta := hT.smul hscalar
  refine ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩
  · apply Matrix.le_iff.mpr
    convert hdelta using 1
    module
  · apply Matrix.le_iff.mpr
    convert hdelta using 1
    module

variable {A₀ B₀ A₁ B₁ : Type*}

/-- Partial transpose on both of Bob's registers. Row and column labels
are grouped as input followed by output. -/
def transposeBob (X : Matrix ((A₀ × B₀) × (A₁ × B₁)) ((A₀ × B₀) × (A₁ × B₁)) ℂ) :
    Matrix ((A₀ × B₀) × (A₁ × B₁)) ((A₀ × B₀) × (A₁ × B₁)) ℂ :=
  Matrix.of fun p q => X ((p.1.1, q.1.2), (p.2.1, q.2.2)) ((q.1.1, p.1.2), (q.2.1, p.2.2))

variable [Fintype A₀] [Fintype B₀] [DecidableEq A₁] [DecidableEq B₁]

/-- The feasibility conditions of Theorem 4.4. The attained score is
parameterized so it can be set to half the global distinguishability
advantage in that theorem. -/
def Feasible (k : ℕ) (ρ σ : Matrix (A₀ × B₀) (A₀ × B₀) ℂ)
    (W Q D : Matrix ((A₀ × B₀) × (A₁ × B₁)) ((A₀ × B₀) × (A₁ × B₁)) ℂ)
    [Fintype A₁] [Fintype B₁] (target : ℝ) : Prop :=
  let I : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := 1
  ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
    0 ≤ W ∧ W ≤ ρ ⊗ₖ I ∧ 0 ≤ Q ∧ Q ≤ σ ⊗ₖ I ∧
    RankBounds k W (transposeBob Q) ∧
    RankBounds k (ρ ⊗ₖ I - W) (transposeBob (σ ⊗ₖ I - Q)) ∧
    (W * D).trace.re = target

/-- The same feasible data, including the prescribed objective value,
remain feasible at every larger Schmidt rank. -/
theorem feasible_mono [Fintype A₁] [Fintype B₁] {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l)
    {ρ σ : Matrix (A₀ × B₀) (A₀ × B₀) ℂ}
    {W Q D : Matrix ((A₀ × B₀) × (A₁ × B₁)) ((A₀ × B₀) × (A₁ × B₁)) ℂ}
    {target : ℝ} (h : Feasible k ρ σ W Q D target) : Feasible l ρ σ W Q D target := by
  obtain ⟨hρ, hσ, hr, hs, hw, hwr, hq, hqs, hfirst, hsecond, hscore⟩ := h
  exact ⟨hρ, hσ, hr, hs, hw, hwr, hq, hqs, rankBounds_mono hk hkl hfirst,
    rankBounds_mono hk hkl hsecond, hscore⟩

end QatlibQuantumEntanglement.Papers.PptChanCost26
