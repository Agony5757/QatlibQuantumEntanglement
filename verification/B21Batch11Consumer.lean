module

import QatlibQuantumEntanglement.Papers.CpDistance25.UniformCorrection
import QatlibQuantumEntanglement.Papers.CvFilter21.FilteredRealignment
import QatlibQuantumEntanglement.Papers.FullSpanWit15.SpanningFace
import QatlibQuantumEntanglement.Papers.PptExtreme07.PptDirections
import QatlibQuantumEntanglement.Papers.QuenchWit23.ConnectedCorrelation
import QatlibQuantumEntanglement.Papers.RealignMom22.MomentBounds
import QatlibQuantumEntanglement.Papers.RecurWit13.RecursiveMap
import QatlibQuantumEntanglement.Papers.RenyiPpt08.ReplicaPurity

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example : (CpDistance25.choi (transposeMap (Fin 2))).trace = 2 :=
  CpDistance25.qubit_transposeChoi_trace

example (V : Fin 3 → Matrix (Fin 2) (Fin 4) ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ((X ⊗ₖ X) * RenyiPpt08.replicaOperator V).trace =
      ((RenyiPpt08.krausOutput V X) ^ 2).trace :=
  RenyiPpt08.trace_replica_eq_output_purity V X

example {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosSemidef) :
    (RecurWit13.qubitReduction X).PosSemidef :=
  RecurWit13.qubitReduction_posSemidef hX

example :
    let a := 1 - (((RealignMom22.correlatedMarginal ^ 2).trace).re)
    a * a * RealignMom22.matrixMoment RealignMom22.centeredCorrelatedRealignment 3 <
      RealignMom22.matrixMoment RealignMom22.centeredCorrelatedRealignment 2 ^ 2 :=
  RealignMom22.correlatedBits_violates_printed_centered_bound

example (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᵀ = X) :
    (QuenchWit23.quarterTurn * X * QuenchWit23.quarterTurnᴴ * QuenchWit23.qubitZ).trace = 0 :=
  QuenchWit23.trace_quarterTurn_Z_eq_zero X hX

example (Z : Set (Fin 2 → ℂ)) (hs : Submodule.span ℂ Z = ⊤)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.PosSemidef)
    (hz : ∀ z ∈ Z, star z ⬝ᵥ (P *ᵥ z) = 0) : P = 0 :=
  (FullSpanWit15.span_eq_top_iff_positive_face_trivial Z).mp hs P hp hz

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (htr : ρ.trace = 1)
    (hppt : (partialTransposeRef ρ).PosSemidef) :
    (SymWit09.realign ρ).trace.re ≤ 1 :=
  CvFilter21.trace_realign_re_le_one_of_ppt ρ htr hppt

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : PptExtreme07.PptDensity ρ)
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hH : H.IsHermitian) (ht : H.trace = 0)
    (hker : ∀ v, ρ *ᵥ v = 0 → H *ᵥ v = 0)
    (hpt : ∀ v, partialTransposeRef ρ *ᵥ v = 0 → partialTransposeRef H *ᵥ v = 0) :
    ∃ t : ℝ, 0 < t ∧ PptExtreme07.PptDensity (ρ + t • H) ∧
      PptExtreme07.PptDensity (ρ - t • H) :=
  PptExtreme07.exists_ppt_endpoints_of_supported hρ hH ht hker hpt
