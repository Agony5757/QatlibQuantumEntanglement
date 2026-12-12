module

public import QatlibQuantumEntanglement.Papers.MdiNonlin21.LocalOutcome
public import QatlibQuantumEntanglement.Papers.MdiNonlin21.WitnessSign
public import Qatlib.Concepts.FiniteLocc.LOCCProgram.Entanglement

/-!
# Nonnegative payoff for arbitrary local measurements

A positive maximally mixed reference outcome normalizes the effective
separable operator. The Eq. (2) bound then applies to the observed
Eq. (3) payoff.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MdiNonlin21

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {D E : ℕ}

private theorem trace_nonneg_of_psd {J : Type*} [Fintype J] {X : Matrix J J ℂ}
    (hX : X.PosSemidef) : 0 ≤ X.trace :=
  Finset.sum_nonneg fun i _ => hX.diag_nonneg (i := i)

private theorem trace_eq_real_of_psd {J : Type*} [Fintype J] {X : Matrix J J ℂ}
    (hX : X.PosSemidef) : (X.trace.re : ℂ) = X.trace := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp (trace_nonneg_of_psd hX)).2

private theorem exists_density_rescale [NeZero D] (X : Operator D) (hX : X.PosSemidef) :
    ∃ (p : ℝ) (Y : Operator D), 0 ≤ p ∧ IsDensityOperator Y ∧ X = (p : ℂ) • Y := by
  by_cases hz : X.trace = 0
  · have hzero := hX.trace_eq_zero_iff.mp hz
    exact ⟨0, outerProduct (Ket (0 : Fin D)), le_rfl,
      outerProduct_density (normalized_ket (0 : Fin D)), by simp [hzero]⟩
  · have hR := trace_eq_real_of_psd hX
    have hpos : 0 < X.trace.re := by
      have hge := (Complex.nonneg_iff.mp (trace_nonneg_of_psd hX)).1
      apply lt_of_le_of_ne hge
      intro h
      exact hz (hR.symm.trans (by simp [← h]))
    have hne : (X.trace.re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨X.trace.re, (X.trace.re : ℂ)⁻¹ • X, hpos.le, ⟨?_, ?_⟩, ?_⟩
    · apply hX.smul
      rw [← Complex.ofReal_inv, Complex.zero_le_real]
      exact inv_nonneg.mpr hpos.le
    · rw [trace_smul, smul_eq_mul]
      calc
        (X.trace.re : ℂ)⁻¹ * X.trace = (X.trace.re : ℂ)⁻¹ * (X.trace.re : ℂ) :=
          congrArg ((X.trace.re : ℂ)⁻¹ * ·) hR.symm
        _ = 1 := inv_mul_cancel₀ hne
    · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

private theorem separableState_of_trace_one [NeZero D] [NeZero E]
    {X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hX : IsSeparable X) (htr : X.trace = 1) :
    IsSeparableState X := by
  apply (isSeparableState_iff_isSeparableMixed X).mpr
  apply isSeparableMixed_of_isSeparableSub _ htr
  obtain ⟨n, A, B, hA, hB, rfl⟩ := hX
  choose p U hp hU hAU using fun i => exists_density_rescale (A i) (hA i)
  choose q V hq hV hBV using fun i => exists_density_rescale (B i) (hB i)
  refine ⟨n, fun i => p i * q i, U, V, fun i => mul_nonneg (hp i) (hq i), hU, hV, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [hAU i, hBV i, Complex.ofReal_mul, ← smul_smul]
  simp only [TensorGate, Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [smul_comm]

/-- If the maximally mixed reference outcome has zero probability,
every trusted input has zero joint-outcome probability on the same
separable source decomposition. -/
theorem jointOutcomeProbability_zero_of_reference_zero {I : Type*} [Fintype I] [NeZero D] [NeZero E]
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (hσ : ∀ i, (σ i).PosSemidef) (hω : ∀ i, (ω i).PosSemidef)
    (hzero : jointOutcomeProbability M N ((D : ℂ)⁻¹ • (1 : Operator D))
      (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ((E : ℂ)⁻¹ • (1 : Operator E)) = 0)
    (τ : Operator D) (ν : Operator E) :
    jointOutcomeProbability M N τ (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ν = 0 := by
  let L i := localOutcomeEffect M (σ i)
  let R i := localOutcomeEffect N (ω i)
  have hL i := localOutcomeEffect_posSemidef M _ hM (hσ i)
  have hR i := localOutcomeEffect_posSemidef N _ hN (hω i)
  have htrace := jointOutcomeProbability_reference_scale M N p σ ω
  rw [hzero, mul_zero] at htrace
  have ht : (effective p L R).trace = 0 := by
    rw [← trace_eq_real_of_psd (effective_separable p L R hp hL hR).posSemidef]
    rw [← htrace, Complex.ofReal_zero]
  rw [jointOutcomeProbability_eq_effective]
  change expectation (effective p L R) _ = 0
  rw [effective_eq_zero_of_trace_eq_zero p L R hp hL hR ht]
  simp [expectation]

/-- The Eq. (3) score is nonnegative on a separable mixture for arbitrary
positive outcome operators and a positive reference trace. Trusted
operators are supplied as transposed products, with the three witness
decompositions required by Eq. (3). -/
theorem arbitraryOutcome_payoff_nonneg {I S : Type*} [Fintype I] [Fintype S]
    [NeZero D] [NeZero E]
    (M : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (N : Matrix (Fin E × Fin E) (Fin E × Fin E) ℂ)
    (p : I → ℝ) (σ : I → Operator D) (ω : I → Operator E)
    (τ : S → Operator D) (ν : S → Operator E)
    (α β γ : S → ℝ)
    (φ ψ : QState (Fin D × Fin E)) (s k : ℝ) (hs : 0 < s) (hk : 0 < k)
    (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hp : ∀ i, 0 ≤ p i) (hσ : ∀ i, (σ i).PosSemidef) (hω : ∀ i, (ω i).PosSemidef)
    (hRef : k = (D : ℝ) * (E : ℝ) *
      jointOutcomeProbability M N ((D : ℂ)⁻¹ • (1 : Operator D))
        (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) ((E : ℂ)⁻¹ • (1 : Operator E)))
    (hW : (∑ j, (α j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)) = parentWitness φ)
    (hH : (∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)).IsHermitian)
    (hA : (∑ j, (γ j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)).IsHermitian)
    (hX : witnessSignal φ ψ =
      (∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)) +
        Complex.I • (∑ j, (γ j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)))
    (hψ : ∀ (a : QState (Fin D)) (b : QState (Fin E)),
      Normalized a → Normalized b → Complex.normSq (star ψ ⬝ᵥ TensorState a b) ≤ s) :
    0 ≤ payoff s k
      (fun j => jointOutcomeProbability M N (τ j)
        (∑ i, (p i : ℂ) • TensorGate (σ i) (ω i)) (ν j))
      α β γ := by
  let L i := localOutcomeEffect M (σ i)
  let R i := localOutcomeEffect N (ω i)
  let Z j := (τ j).transpose ⊗ₖ (ν j).transpose
  simp_rw [jointOutcomeProbability_eq_effective]
  change 0 ≤ payoff s k (fun j => expectation (effective p L R) (Z j)) α β γ
  rw [payoff_eq_scaled_functional p L R Z α β γ s k hs.ne' hk.ne']
  rw [show (∑ j, (α j : ℂ) • Z j) = parentWitness φ from hW]
  have hL i := localOutcomeEffect_posSemidef M _ hM (hσ i)
  have hR i := localOutcomeEffect_posSemidef N _ hN (hω i)
  have hkRe := hRef.trans (jointOutcomeProbability_reference_scale M N p σ ω)
  have htrace : (effective p L R).trace = (k : ℂ) :=
    (trace_eq_real_of_psd (effective_separable p L R hp hL hR).posSemidef).symm.trans (congrArg Complex.ofReal hkRe.symm)
  obtain ⟨hsep, ht⟩ := conditioned_separable p L R hp hL hR k hk htrace
  exact mul_nonneg hk.le
    (functional_nonneg_of_separable _ _ _ φ ψ s hs
      (separableState_of_trace_one hsep ht) hH hA hX hψ)

end QatlibQuantumEntanglement.Papers.MdiNonlin21
