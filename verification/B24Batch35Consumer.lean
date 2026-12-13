module

import QatlibQuantumEntanglement.Papers.AllStatesNet22.ConjugationFlag
import QatlibQuantumEntanglement.Papers.ContextRobust18.KcbsPentagon
import QatlibQuantumEntanglement.Papers.InfEmbezzle25.FiniteCatalystPurity
import QatlibQuantumEntanglement.Papers.MaxEntMub18.FourierGramSum
import QatlibQuantumEntanglement.Papers.ToricQudit25.OrientedToricCommute
import QatlibQuantumEntanglement.Papers.TwoQubitRob24.IdealBellBlocks
import QatlibQuantumEntanglement.Papers.UnivRobust26.FiniteChoiWeakDuality
import QatlibQuantumEntanglement.Papers.XorRobust12.XorPhasePolynomial

open Matrix QatlibQuantumEntanglement.Papers
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped Kronecker ComplexOrder

example (B : ZMod 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ j, (MaxEntMub18.mixed (MaxEntMub18.fourier 3 1) B j)ᴴ *
      MaxEntMub18.mixed (MaxEntMub18.fourier 3 1) B j) = ∑ k, (B k)ᴴ * B k :=
  MaxEntMub18.fourier_gram_sum 3 1 (by simp) B

example (a b : ZMod 3) :
    ToricQudit25.pairing (![a,a] : Fin 2 → ZMod 3) ![b,-b] = 0 :=
  ToricQudit25.two_edge_cancellation a b

example (C A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((C ⊗ₖ A) * (C ⊗ₖ A)).trace = (C * C).trace * (A * A).trace :=
  InfEmbezzle25.tensor_purity C A

example (f : (Fin 2 → Bool) → ℝ) (θ : Fin 2 → ℝ) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      XorRobust12.score f t θ =
        ‖XorRobust12.polynomial f (fun i => Complex.exp ((θ i : ℂ) * Complex.I))‖ :=
  XorRobust12.global_phase_attains f θ

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρᵀ * (Aᵀ ⊗ₖ Bᵀ)).trace = (ρ * (A ⊗ₖ B)).trace :=
  AllStatesNet22.conjugated_born_pair ρ A B

example : (∑ i, (ContextRobust18.event i 2)^2) = Real.sqrt 5 :=
  ContextRobust18.reference_value

example (Y : Operator 2) (Ω K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hΩ : Ω.PosSemidef) (htr : PartialTrace Ω = 1)
    (hY : (TensorGate Y (1 : Operator 2) - K).PosSemidef) :
    (K * Ω).trace.re ≤ Y.trace.re :=
  UnivRobust26.choi_objective_le_dual_trace Y Ω K hΩ htr hY

example :
    PartialTrace (TwoQubitRob24.blockOperator
      (FullBloch25.observable ![0,0,1]) (FullBloch25.observable ![1,0,0])) = 1 :=
  TwoQubitRob24.ideal_blocks_partialTrace
