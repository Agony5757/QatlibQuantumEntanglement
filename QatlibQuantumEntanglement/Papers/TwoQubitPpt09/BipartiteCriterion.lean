module

public import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.Mixtures
public import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.LocalBound
public import Qatlib.Concepts.Information.Entropy.FiniteLocc.LOCCProgram.EntanglementDefs

/-!
# Bipartite extended Bloch criterion

Theorem 1 of [LiEtAl2025] combines the local bounds of Lemma 1 with the
extended-tensor calculation of Appendix C.1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoQubitPpt09

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath
open scoped Kronecker ComplexOrder

/-- Theorem 1, Eq. (6), for finite nonempty bipartite density spaces. The
local traceless operators are orthogonal at the source's Hilbert–Schmidt
normalizations and the extended tensor can be rectangular. -/
theorem extendedOf_traceNorm_le_of_separable {D E : ℕ} [NeZero D] [NeZero E]
    {p q r s X Y : Type*}
    [Fintype p] [Fintype q] [Fintype r] [Fintype s] [Fintype X] [Fintype Y]
    [DecidableEq p] [DecidableEq q] [DecidableEq r] [DecidableEq s] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) (hρ : IsSeparableMixed ρ)
    (G : X → Matrix (Fin D) (Fin D) ℂ) (H : Y → Matrix (Fin E) (Fin E) ℂ)
    (kA kB : ℝ) (hkA : 0 < kA) (hkB : 0 < kB)
    (hG : ∀ i, (G i).trace = 0) (hH : ∀ i, (H i).trace = 0)
    (hGorth : ∀ i j, ((G i).conjTranspose * G j).trace = if i = j then (kA : ℂ) else 0)
    (hHorth : ∀ i j, ((H i).conjTranspose * H j).trace = if i = j then (kB : ℂ) else 0)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    (extendedOf ρ G H (((D : ℝ) / kA : ℝ) : ℂ) (((E : ℝ) / kB : ℝ) : ℂ) u v α β).traceNorm ≤
      Real.sqrt ((∑ i, Complex.normSq (u i)) +
        (∑ i, Complex.normSq (α i)) * ((D : ℝ) ^ 2 - D) / kA) *
      Real.sqrt ((∑ i, Complex.normSq (v i)) +
        (∑ i, Complex.normSq (β i)) * ((E : ℝ) ^ 2 - E) / kB) := by
  obtain ⟨n, w, A, B, hw0, hw, hA, hB, rfl⟩ := hρ
  have hL (i : Fin n) :
      (∑ j, Complex.normSq ((((D : ℝ) / kA : ℝ) : ℂ) * (A i * G j).trace)) ≤
        ((D : ℝ) ^ 2 - D) / kA := by
    simpa only [Fintype.card_fin] using local_coefficients_bound (A i) (hA i).1 (hA i).2 G kA hkA hG hGorth
  have hR (i : Fin n) :
      (∑ j, Complex.normSq ((((E : ℝ) / kB : ℝ) : ℂ) * (B i * H j).trace)) ≤
        ((E : ℝ) ^ 2 - E) / kB := by
    simpa only [Fintype.card_fin] using local_coefficients_bound (B i) (hB i).1 (hB i).2 H kB hkB hH hHorth
  simpa only [TensorGate, mul_div_assoc] using
    extendedOf_separable_traceNorm_le A B (fun i => (hA i).2) (fun i => (hB i).2)
      w hw0 hw G H _ _ u v α β _ _ hL hR

end QatlibQuantumEntanglement.Papers.TwoQubitPpt09
