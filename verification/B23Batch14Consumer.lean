module

import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
import QatlibQuantumEntanglement.Papers.CollinsGisin03.ThreeSettingInequality
import QatlibQuantumEntanglement.Papers.CvBellCtx26.FiniteBinning
import QatlibQuantumEntanglement.Papers.ElegantBell24.BellSquares
import QatlibQuantumEntanglement.Papers.IncompatLhv15.ParentMeasurement
import QatlibQuantumEntanglement.Papers.InvTsirel14.SpectralBellBound
import QatlibQuantumEntanglement.Papers.LhvEntangled14.FiniteLocalPolytope
import QatlibQuantumEntanglement.Papers.SpectralCglmp25.ModularBellBound

open Matrix
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

example (x y : Bool) : ∑ b, CausalChsh25.prBox x y true b = 1 / 2 :=
  CausalChsh25.prBox_left_marginal x y true

example (g : Matrix (Fin 2) (Fin 3) ℝ) (u : Fin 2 → Fin 4 → ℝ) (v : Fin 3 → Fin 4 → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) (hv : ∀ j, ∑ k, v j k ^ 2 ≤ 1) :
    |InvTsirel14.value g u v| ≤ ‖g‖ * Real.sqrt ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 3)) :=
  InvTsirel14.abs_value_le_spectral g u v hu hv

example (D : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (Y : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (h : (ElegantBell24.bell D Y).IsHermitian) :
    (ElegantBell24.energy D Y - (ElegantBell24.bell D Y + ElegantBell24.bell D Y)).PosSemidef :=
  ElegantBell24.energy_sub_bell_posSemidef D Y h

example (a b : Fin 3 → Bool) :
    CollinsGisin03.value (fun i => CollinsGisin03.bit (a i)) (fun j => CollinsGisin03.bit (b j))
      (fun i j => CollinsGisin03.bit (a i) * CollinsGisin03.bit (b j)) ≤ 0 :=
  CollinsGisin03.deterministic_bound a b

example (w : Fin 2 → ℝ) (p : Fin 2 → Fin 3 → Bool → ℝ) (q : Fin 2 → Fin 4 → Bool → ℝ)
    (hp : ∀ h x, ∑ a, p h x a = 1) (hq : ∀ h y, ∑ b, q h y b = 1) :
    LhvEntangled14.correlation w p q 0 1 true false =
      ∑ s, ∑ t, LhvEntangled14.vertexWeight w p q s t * LhvEntangled14.vertex s t 0 1 true false :=
  LhvEntangled14.correlation_eq_vertex_mixture w p q hp hq 0 1 true false

example (f : Fin 6 → Fin 4) (g : Fin 4 → Bool) (p : Fin 6 → ℝ) :
    CvBellCtx26.push g (CvBellCtx26.push f p) = CvBellCtx26.push (g ∘ f) p :=
  CvBellCtx26.push_comp f g p

example (a₁ a₂ b₁ b₂ : ℤ) : SpectralCglmp25.score 4 a₁ a₂ b₁ b₂ ≤ 2 :=
  SpectralCglmp25.deterministic_bound 4 a₁ a₂ b₁ b₂ (by decide)

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (E : Matrix (Fin 2) (Fin 2) ℂ) (F : Matrix (Fin 3) (Fin 3) ℂ) (η : ℂ) (he : E.trace = 1) :
    IncompatLhv15.born ρ (η • E + ((1 - η) * (1 / 2 : ℂ)) • 1) F =
      IncompatLhv15.born (η • ρ + ((1 - η) * (1 / 2 : ℂ)) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ IncompatLhv15.bobState ρ)) E F :=
  IncompatLhv15.born_noisy_left_eq ρ E F η (1 / 2) he
