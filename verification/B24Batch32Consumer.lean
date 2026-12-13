module

import QatlibQuantumEntanglement.Papers.AntiScale26.AnticommutingSums
import QatlibQuantumEntanglement.Papers.CompositeNet23.ShiftsMeasurementComplement
import QatlibQuantumEntanglement.Papers.ElegantSelf17.ElegantBellReference
import QatlibQuantumEntanglement.Papers.ExpTilt18.IdealTiltedScore
import QatlibQuantumEntanglement.Papers.GeomPure19.CenteredSchmidtCorrelations
import QatlibQuantumEntanglement.Papers.ProjectGhz17.ProjectedGhzPair
import QatlibQuantumEntanglement.Papers.QuditGraph22.FiniteWeylPhase
import QatlibQuantumEntanglement.Papers.RobustSteer22.PauliSteeringSpectrum

open QatlibQuantumEntanglement.Papers

example (a b : ℝ) (h : a^2+b^2 = 1) :
    let t := 2*a*b
    let r := a^2-b^2
    let d := Real.sqrt (1+t^2)
    let α := 2*r/d
    (Matrix.vecMulVec (ExpTilt18.target a b) (ExpTilt18.target a b) *
      ExpTilt18.idealOperator α (1/d) (t/d)).trace = Real.sqrt (8 + 2*α^2) :=
  ExpTilt18.normalized_score a b h

example (t : ZMod 3) (v : ZMod 3 → ℂ) :
    (∑ i, Complex.normSq (QuditGraph22.shift t v i)) = ∑ i, Complex.normSq (v i) :=
  QuditGraph22.shift_norm t v

example : CompositeNet23.complement.trace = 4 :=
  CompositeNet23.complement_trace

example (a b : ℝ) (h : a^2+b^2=1) :
    (∑ x : Bool, ∑ y : Bool,
      ProjectGhz17.projected a b (fun _ : Fin 3 => fun _ => (Real.sqrt 2)⁻¹) x y ^ 2) =
        ((Real.sqrt 2)⁻¹ ^ Fintype.card (Fin 3)) ^ 2 :=
  ProjectGhz17.all_plus_mass a b h

example (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℝ)
    (hU : ∀ i, U i * U i = 1)
    (hanti : ∀ i j, i ≠ j → U i * U j + U j * U i = 0) (hw : ∑ i, w i ^ 2 = 1) :
    (∑ i, w i • U i) * (∑ i, w i • U i) = 1 :=
  AntiScale26.normalized_involution U w hU hanti hw

example :
    (∑ i, ∑ j, ElegantSelf17.coefficients i j *
      FullBloch25.correlation (ElegantSelf17.alice i) (ElegantSelf17.bob j)) =
        4 * Real.sqrt 3 :=
  ElegantSelf17.ideal_score

example (s : Fin 3 → Bool) :
    RobustSteer22.operator s * RobustSteer22.operator s = (1 / 3 : ℝ) • 1 :=
  RobustSteer22.operator_square s

open scoped Kronecker in
example (a b z x w y : ℝ) (h : a^2+b^2=1) :
    GeomPure19.expected a b (GeomPure19.direction z x ⊗ₖ GeomPure19.direction w y) -
      GeomPure19.expected a b (GeomPure19.direction z x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        GeomPure19.expected a b ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ GeomPure19.direction w y) =
      (2*a*b)^2*z*w + 2*a*b*x*y :=
  GeomPure19.centered_correlation a b z x w y h
