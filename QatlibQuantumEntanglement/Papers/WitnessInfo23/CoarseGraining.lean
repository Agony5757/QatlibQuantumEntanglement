module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Information lost by taking the sign of a witness

Cavalcanti, Scala, Mandarino and Lupo, arXiv:2308.07744v1, §II, Eqs. (2)–(5). The joint law
of the witness value and entanglement label is mapped by the sign test.
Relative entropy to the product of the marginals gives mutual
information and satisfies data processing under this map.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WitnessInfo23

open MeasureTheory InformationTheory
open scoped ENNReal

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Mutual information of the joint law, measured in bits. -/
noncomputable def mutualInformationBits (joint : Measure (X × Y)) : ℝ≥0∞ :=
  klDiv joint (joint.fst.prod joint.snd) * ENNReal.ofReal ((Real.log 2)⁻¹)

/-- A deterministic measurable coarse-graining of the first coordinate
cannot increase its mutual information with the other coordinate. -/
theorem mutualInformationBits_map_left_le (joint : Measure (X × Y))
    [IsProbabilityMeasure joint] {f : X → Z} (hf : Measurable f) :
    mutualInformationBits (joint.map (Prod.map f id)) ≤ mutualInformationBits joint := by
  have hmap : Measurable (Prod.map f (id : Y → Y)) := (hf.comp measurable_fst).prodMk measurable_snd
  have hfst : (joint.map (Prod.map f id)).fst = joint.fst.map f := by
    change (joint.map (Prod.map f id)).map Prod.fst = (joint.map Prod.fst).map f
    rw [Measure.map_map measurable_fst hmap, Measure.map_map hf measurable_fst]
    rfl
  have hsnd : (joint.map (Prod.map f id)).snd = joint.snd := by
    change (joint.map (Prod.map f id)).map Prod.snd = joint.map Prod.snd
    rw [Measure.map_map measurable_snd hmap]
    rfl
  unfold mutualInformationBits
  rw [hfst, hsnd, ← Measure.map_id (μ := joint.snd), Measure.map_prod_map _ _ hf measurable_id]
  gcongr
  simpa only [Measure.map_id] using klDiv_map_le joint (joint.fst.prod joint.snd) hmap

/-- The detected label in Eq. (4) is true precisely for negative witness
expectation. -/
noncomputable def witnessSign (value : ℝ) : Bool :=
  if value < 0 then true else false

/-- Equation (4) is a measurable deterministic function of the recorded
expectation. -/
theorem measurable_witnessSign : Measurable witnessSign := by
  unfold witnessSign
  exact Measurable.ite (measurableSet_Iio (a := (0 : ℝ))) measurable_const measurable_const

/-- The information available from the sign is at most that available
from the full witness expectation. The prior over labels and the law
of the witness value are arbitrary. -/
theorem sign_information_le (joint : Measure (ℝ × Y)) [IsProbabilityMeasure joint] :
    mutualInformationBits (joint.map (Prod.map witnessSign id)) ≤ mutualInformationBits joint :=
  mutualInformationBits_map_left_le joint measurable_witnessSign

end QatlibQuantumEntanglement.Papers.WitnessInfo23
