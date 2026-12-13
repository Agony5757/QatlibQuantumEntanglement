module

import QatlibQuantumEntanglement.Papers.GraphError09.GraphErrorProjector
import QatlibQuantumEntanglement.Papers.ConnesTsi10.FiniteTensorModel
import QatlibQuantumEntanglement.Papers.WeakBell25.WeakPhaseChsh
import QatlibQuantumEntanglement.Papers.LogicalBell12.WeightedLogicalBound
import QatlibQuantumEntanglement.Papers.SymDimBell26.PartySwapAveraging
import QatlibQuantumEntanglement.Papers.HepBell09.HadronSingletCorrelation
import QatlibQuantumEntanglement.Papers.CompactBell13.CompactEightParty
import QatlibQuantumEntanglement.Papers.SmellBell26.SmellEqualityPatterns

open QatlibQuantumEntanglement.Papers
open scoped Kronecker

example {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] (C : Finset I)
    (v : K → I → ℂ) (h : ∀ k i, i ∉ C → v k i = 0) (hn : (GraphError09.outputDensity v).trace = 1) :
    (GraphError09.tolerated C * GraphError09.outputDensity v).trace = 1 :=
  GraphError09.tolerated_expectation C v h hn

example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ) :
    (ρ * (E ⊗ₖ F)).trace =
      (ρ * ((E ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ F))).trace :=
  ConnesTsi10.trace_event_eq ρ E F

example (κ σ : ℝ) (hκ : 0 ≤ κ) :
    (∃ a a' b b', 2 < |WeakBell25.score (WeakBell25.visibility κ σ) a a' b b'|) ↔
      1 / Real.sqrt 2 < WeakBell25.visibility κ σ :=
  WeakBell25.violation_iff κ σ hκ

example {S I : Type*} [Fintype S] [Fintype I] (q : S → ℝ) (holds : S → I → Bool)
    (hq : ∀ s, 0 ≤ q s) (hn : ∑ s, q s = 1) (h : ∀ s, ∃ i, holds s i = false) :
    ∑ i, LogicalBell12.probability q (fun s => holds s i) ≤ (Fintype.card I : ℝ) - 1 :=
  LogicalBell12.inconsistent_bound q holds hq hn h

example {I : Type*} [Fintype I] (β p : SymDimBell26.Table I) (hβ : SymDimBell26.swap β = β) :
    SymDimBell26.value β (SymDimBell26.symmetrize p) = SymDimBell26.value β p :=
  SymDimBell26.value_symmetrize β p hβ

example (a b : Fin 3 → ℝ) :
    HepBell09.correlation a b = -(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) :=
  HepBell09.correlation_eq a b

example (a : CompactBell13.Responses) : |CompactBell13.score a| = 1 :=
  CompactBell13.score_abs_eq_one a

example {H X Y L : Type*} [Fintype H] [Fintype X] [Fintype L]
    (h : Fintype.card X + 1 ≤ Fintype.card L) (w : H → ℝ) (P : X → Y → ℝ) :
    (∃ a : H → X → L, ∃ b : H → Y → L, SmellBell26.probabilities w a b = P) ↔
    (∃ a : H → X → Option X, ∃ b : H → Y → Option X, SmellBell26.probabilities w a b = P) :=
  SmellBell26.probabilities_saturation h w P
