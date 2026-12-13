module

import QatlibQuantumEntanglement.Papers.ChainTsirel12.InformationChainBudget
import QatlibQuantumEntanglement.Papers.AllIncompat23.BilateralSharpness
import QatlibQuantumEntanglement.Papers.BellEntang20.StochasticDistance
import QatlibQuantumEntanglement.Papers.OriginalBell09.OriginalBellMomentBound
import QatlibQuantumEntanglement.Papers.SingleShot20.IndependentWinningRounds
import QatlibQuantumEntanglement.Papers.DistillBell05.FiniteHeraldedFiltering
import QatlibQuantumEntanglement.Papers.TransPerfect13.TranslationMonogamy
import QatlibQuantumEntanglement.Papers.MultiCond24.MultiSettingSignedRows

open QatlibQuantumEntanglement.Papers Matrix Filter Topology
open scoped ComplexOrder

example (I one : ℕ → ℝ) (n : ℕ) (bits : ℝ)
    (h₀ : I 0=0) (hend : I n≤bits) (hincr : ∀ i<n, one i ≤ I (i+1)-I i) :
    ∑ i ∈ Finset.range n, one i ≤ bits :=
  ChainTsirel12.independent_input_budget I one n bits h₀ hend hincr

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a a' b b' : E) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : ‖a‖≤1) (ha' : ‖a'‖≤1) (hb : ‖b‖≤1) (hb' : ‖b'‖≤1)
    (h : (s*t)*Real.sqrt 2 ≤ 1) :
    |AllIncompat23.score (s • a) (s • a') (t • b) (t • b')| ≤ 2 :=
  AllIncompat23.scaled_score_abs_le_two a a' b b' s t hs ht ha ha' hb hb' h

example {I O : Type*} [Fintype I] [Fintype O] (K : I → O → ℝ) (p q : I → ℝ)
    (hk : ∀ i o, 0≤K i o) (hn : ∀ i, ∑ o, K i o=1) :
    BellEntang20.distance (BellEntang20.process K p) (BellEntang20.process K q) ≤
      BellEntang20.distance p q :=
  BellEntang20.process_distance_le K p q hk hn

example {H : Type*} [Fintype H] (w a a' b c : H → ℝ) (σ : ℝ)
    (hw : ∀ i, 0≤w i) (hn : ∑ i, w i=1)
    (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1) (hc : ∀ i, |c i|≤1)
    (h : 0 ≤ ∑ i, w i*c i*(b i-σ*a' i)) :
    |OriginalBell09.meanPair w a b-OriginalBell09.meanPair w a c| ≤
      1-σ*OriginalBell09.meanPair w a' c :=
  OriginalBell09.original_bound w a a' b c σ hw hn ha hb hc h

example (p : ℝ) (h₀ : 0≤p) (h₁ : p<1) :
    Tendsto (fun n => SingleShot20.allWin (fun _ : Fin n => p)) atTop (𝓝 0) :=
  SingleShot20.allWin_tendsto p h₀ h₁

example {I J : Type*} [Fintype I] [Fintype J] (K : Matrix J I ℂ) (ρ : Matrix I I ℂ)
    (h : ρ.PosSemidef) (s : ℝ) (hs : 0 < s) (hw : (DistillBell05.unnormalized K ρ).trace = s) :
    (DistillBell05.postselect K ρ).PosSemidef ∧ (DistillBell05.postselect K ρ).trace=1 :=
  DistillBell05.postselect_state K ρ h s hs hw

example {G : Type*} [AddCommGroup G] (F : G → G → ℝ)
    (h : ∀ i j d, F (i+d) (j+d)=F i j)
    (hmono : ∀ i j k, i≠j → j≠k → i≠k → (F i j)^2+(F j k)^2≤8)
    (i d : G) (hd : d≠0) (h₂ : d+d≠0) : |F i (i+d)|≤2 :=
  TransPerfect13.translated_abs_le_two F h hmono i d hd h₂

example {I : Type*} [Fintype I] [DecidableEq I] (b₀ : Bool) (b : I → Bool) :
    ∃ a, MultiCond24.value a b₀ b = ∑ x : I → Bool, |1+∑ i, MultiCond24.sign (x i)| :=
  MultiCond24.local_value_attained b₀ b
