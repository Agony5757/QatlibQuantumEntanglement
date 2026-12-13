module

import QatlibQuantumEntanglement.Papers.ConcurBell19.SchmidtConcurrenceEnergy
import QatlibQuantumEntanglement.Papers.WignerBell20.WignerIntensityFringes
import QatlibQuantumEntanglement.Papers.DataTsirel11.BiasTsirelsonBound
import QatlibQuantumEntanglement.Papers.CompBell25.MdlChshFacet
import QatlibQuantumEntanglement.Papers.MinorityBell08.MinorityParityPayoff
import QatlibQuantumEntanglement.Papers.ParityBell20.PhaseParityExamples
import QatlibQuantumEntanglement.Papers.ExpandBell23.ExpandedConditionalBounds
import QatlibQuantumEntanglement.Papers.BlochColor13.AntipodalColourPaths

open QatlibQuantumEntanglement.Papers

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2+b^2=1) :
    ConcurBell19.nonlocality (NessBell20.energy (a^2) 0 0 (b^2) (a*b) 0) =
      ConcurBell19.concurrence a b :=
  ConcurBell19.schmidt_nonlocality a b ha hb h

example (g : ℝ) (hg : 0 ≤ g) :
    2 < 2 * Real.sqrt 2 * WignerBell20.visibility g ↔
      g < (Real.sqrt 2-1)/(3-Real.sqrt 2) :=
  WignerBell20.envelope_violation_iff g hg

example (E : Bool → Bool → ℝ) (h : DataTsirel11.firstBias E ^ 2 + DataTsirel11.secondBias E ^ 2 ≤ 1) :
    |E false false + E false true + E true false - E true true| ≤ 2 * Real.sqrt 2 :=
  DataTsirel11.tsirelson_of_bias_disk E h

example (l h : ℝ) (p : Bool → Bool → ℝ) (a b : Bool → Bool)
    (hl : 0 ≤ l) (hh : l ≤ h) (hp : ∀ x y, l ≤ p x y ∧ p x y ≤ h) :
    CompBell25.expression l h (CompBell25.event p a b) ≤ 0 :=
  CompBell25.deterministic_bound l h p a b hl hh hp

example (b : Fin 4 → Bool) : MinorityBell08.payoff b = (1-MinorityBell08.parity b)/8 :=
  MinorityBell08.payoff_eq_parity b

example :
    2 * Real.sqrt 2 < |ParityBell20.score (ParityBell20.powerCorrelation (1/3))
      (Real.pi/4) (-(Real.pi/4)) (Real.pi/2)| :=
  ParityBell20.cube_root_score_gt

example {C O : Type*} [Fintype C] [Fintype O] (w : C → ℝ) (p s : C → O → ℝ) (η : C → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hp : ∀ c o, 0 ≤ p c o) (hn : ∀ c, ∑ o, p c o = 1)
    (hb : ∀ c o, s c o ≤ η c) :
    ExpandBell23.expanded w p s ≤ ∑ c, w c * η c :=
  ExpandBell23.expanded_le w p s η hw hp hn hb

example {X : Type*} (opp : X → X) (x : ℕ → X) (n : ℕ) (hx : x n = opp (x 0))
    (colour : X → Bool) (hc : ∀ t, colour (opp t) ≠ colour t) :
    ∃ i < n, colour (x i) ≠ colour (x (i+1)) :=
  BlochColor13.antipodal_changes opp x n hx colour hc
