module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PartialTraceCovariance

/-!
# The finite Choi objective bound from a dual slack

ArXiv:2603.19612v1, App. A, Eqs. (A2)–(A5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.UnivRobust26

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- A feasible dual slack bounds every Choi objective with the
prescribed identity partial trace. The objective kernel can be the
weighted sum of the source and transpose-paired reference states. -/
theorem choi_objective_le_dual_trace {D E : ℕ} (Y : Operator D)
    (Ω K : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (hΩ : Ω.PosSemidef) (htr : PartialTrace Ω = 1)
    (hY : (TensorGate Y (1 : Operator E) - K).PosSemidef) :
    (K * Ω).trace.re ≤ Y.trace.re := by
  have htrace : (TensorGate Y (1 : Operator E) * Ω).trace = Y.trace := by
    rw [← trace_partialTrace, partialTrace_mul_tensorLeft D E Y, htr, Matrix.mul_one]
  have h := trace_mul_posSemidef_nonneg hY hΩ
  rw [Matrix.sub_mul, Matrix.trace_sub, htrace] at h
  have hre := (Complex.le_def.mp h).1
  simpa only [Complex.zero_re, Complex.sub_re, sub_nonneg] using hre

end QatlibQuantumEntanglement.Papers.UnivRobust26
