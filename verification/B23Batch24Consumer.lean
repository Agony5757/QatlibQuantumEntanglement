module

import QatlibQuantumEntanglement.Papers.TemporalSqueez20.TemporalAnticommutator
import QatlibQuantumEntanglement.Papers.DetectZoo02.LossAssignedChsh
import QatlibQuantumEntanglement.Papers.ChannelCompat17.CompatibleJointBell
import QatlibQuantumEntanglement.Papers.TraceDyn22.EffectiveTracePart
import QatlibQuantumEntanglement.Papers.TopoBell24.DimerBellWeights
import QatlibQuantumEntanglement.Papers.NumberSsr10.TwoCopySectorWeights
import QatlibQuantumEntanglement.Papers.ParityChsh25.ParityChshVectorBound
import QatlibQuantumEntanglement.Papers.FourSetting07.FourSettingLocalTable

open QatlibQuantumEntanglement.Papers Matrix

example {I : Type*} [Fintype I] [DecidableEq I] (ρ A B : Matrix I I ℂ) :
    TemporalSqueez20.temporal ρ A B = (1/2 : ℂ) * (ρ * (A*B+B*A)).trace :=
  TemporalSqueez20.temporal_eq ρ A B

example (η : ℝ) (hη : 0 < η) :
    2 < η^2*(2*Real.sqrt 2)+2*(1-η)^2 ↔ 2/(1+Real.sqrt 2) < η :=
  DetectZoo02.threshold_iff η hη

example (p : Bool → Bool → ChannelCompat17.JointOutcome → ℝ)
    (w : ChannelCompat17.JointOutcome → ℝ)
    (hp : ∀ x a q, 0 ≤ p x a q) (hn : ∑ q, w q = 1)
    (hm : ∀ x q, p x false q + p x true q = w q) :
    |BellAssump24.value (ChannelCompat17.corr p)| ≤ 2 :=
  ChannelCompat17.joint_output_chsh p w hp hn hm

example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A B : Matrix I I ℂ) :
    A*B - B*A ≠ 1 :=
  TraceDyn22.no_finite_canonical_pair A B

example {L V : Type*} [Fintype L] (ε : ℝ) (strong weak : L → V × V) (a : V → Bool → Bool)
    (h₀ : 0 ≤ 1+ε) (h₁ : 0 ≤ 1-ε) :
    |TopoBell24.dimerScore ε strong weak a| ≤ 4 * Fintype.card L :=
  TopoBell24.dimer_abs_le ε strong weak a h₀ h₁

example : NumberSsr10.sectorScore 2 (2*Real.sqrt 2) 2 = 1+Real.sqrt 2 :=
  NumberSsr10.sector_score_attained

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a₀ a₁ b₀ b₁ : E)
    (ha₀ : ‖a₀‖ ≤ 1) (ha₁ : ‖a₁‖ ≤ 1) (hb₀ : ‖b₀‖ ≤ 1) (hb₁ : ‖b₁‖ ≤ 1) :
    |ParityChsh25.vectorValue a₀ a₁ b₀ b₁| ≤ Real.sqrt 2 :=
  ParityChsh25.vector_abs_le a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁

example (a b : Fin 4 → Bool) : FourSetting07.score a b ≤ 0 :=
  FourSetting07.score_le_zero a b
