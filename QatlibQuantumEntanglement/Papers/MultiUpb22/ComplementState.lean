module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.PPTSubtraction
import QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement

/-!
# Normalized complements of orthogonal product families

Sun, Wang and Li, arXiv:2212.02446v1, §IV, Eq. (17).
An orthonormal product family gives a positive trace-one complement,
and its partial transpose is the complement of the partially conjugated
family at each product cut.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiUpb22

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker MatrixOrder

variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
variable [DecidableEq A] [DecidableEq B] [DecidableEq K]

/-- The column matrix whose columns are the given product vectors. -/
def productColumns (a : K → A → ℂ) (b : K → B → ℂ) : Matrix (A × B) K ℂ :=
  fun p k => a k p.1 * b k p.2

/-- The complementary projector divided by the dimension of its range. -/
noncomputable def complementState (a : K → A → ℂ) (b : K → B → ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  (((Fintype.card (A × B) : ℂ) - Fintype.card K)⁻¹) •
    (1 - ∑ k, pureState (prodVec (a k) (b k)))

/-- Equation (17) has unit trace and is positive before and after
transposing the reference factor of any supplied product cut. -/
theorem complementState_ppt_density (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1)
    (hdim : Fintype.card K < Fintype.card (A × B)) :
    (complementState a b).PosSemidef ∧ (complementState a b).trace = 1 ∧
      (partialTransposeRef (complementState a b)).PosSemidef :=
  QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement.complementState_ppt_density a b hab hdim

/-- The complement is entangled across the supplied product cut whenever
unextendibility holds across that cut. -/
theorem complementState_not_separable (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1)
    (hdim : Fintype.card K < Fintype.card (A × B))
    (hu : ∀ u : A → ℂ, ∀ v : B → ℂ,
      (productColumns a b)ᴴ *ᵥ prodVec u v = 0 → prodVec u v = 0) :
    ¬ IsSeparable (complementState a b) :=
  QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement.complementState_not_separable a b hab hdim hu

end QatlibQuantumEntanglement.Papers.MultiUpb22
