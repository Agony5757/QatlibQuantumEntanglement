module

import QatlibQuantumEntanglement.Papers.IntensityBell20.IntensityMajority
import QatlibQuantumEntanglement.Papers.PostSpace17.SettingPostselection
import QatlibQuantumEntanglement.Papers.TightCtx22.ContextualProjectorPairings
import QatlibQuantumEntanglement.Papers.MemoryBell02.HistoryConditionedWins
import QatlibQuantumEntanglement.Papers.PureBipBell21.SchmidtRankBound
import QatlibQuantumEntanglement.Papers.CommBell19.AdditiveCommunicationScore
import QatlibQuantumEntanglement.Papers.UnentPhot25.FourPhotonFringe

open QatlibQuantumEntanglement.Papers Matrix
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped Kronecker

example (n₀ n₁ : ℕ) (h : Odd (n₀+n₁)) :
    IntensityBell20.readout n₁ n₀ = !(IntensityBell20.readout n₀ n₁) :=
  IntensityBell20.odd_swap n₀ n₁ h

example : PostSpace17.correlation false false + PostSpace17.correlation false true +
    PostSpace17.correlation true false - PostSpace17.correlation true true = 4 :=
  PostSpace17.conditional_score

example {I : Type*} [Fintype I] [DecidableEq I] (P Q : Matrix I I ℂ) :
    TightCtx22.probability P Q = (maximallyEntangledProjector * (Pᵀ ⊗ₖ Q)).trace :=
  TightCtx22.probability_born P Q

example {L : Type*} [Fintype L] (w : L → ℝ) (a b : L → Bool → Bool)
    (hw : ∀ k, 0≤w k) (hn : ∑ k, w k=1) : MemoryBell02.success w a b≤3/4 :=
  MemoryBell02.conditional_success_le w a b hw hn

example {I : Type*} [Fintype I] (w : I → ℝ) (h : ∀ i, 0≤w i) (hn : ∑ i, w i=1) :
    PureBipBell21.schmidtTerm w ≤ Fintype.card I :=
  PureBipBell21.schmidtTerm_le_rank w h hn

example {M : Type*} [AddCommGroup M] (a b offset target : M) :
    CommBell19.guess a b offset = offset+target ↔ a+b=target :=
  CommBell19.guess_matches a b offset target

example (k V a b : ℝ) (hk : 0 < k) :
    UnentPhot25.correlation k V a b = V*Real.cos (a+b) :=
  UnentPhot25.correlation_eq k V a b hk
