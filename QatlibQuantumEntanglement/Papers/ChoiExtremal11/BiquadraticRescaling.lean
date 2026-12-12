module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport of nonnegative extremal biquadratic forms

arXiv:1106.4279v1, §III, Eqs. (8)–(9). Independently rescaling the
coordinates of one input preserves the cone of nonnegative
biquadratic forms. Nonzero rescalings preserve extremality as well.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChoiExtremal11

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A real form homogeneous of degree two in each of its two inputs. -/
def IsBiquadratic (F : (I → ℝ) → (J → ℝ) → ℝ) : Prop :=
  ∃ T : I → I → J → J → ℝ,
    ∀ x y, F x y = ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * x i * x j * y k * y l

/-- A form lies in the cone when it is biquadratic and nonnegative
at every pair of inputs. -/
def BiquadraticNonnegative (F : (I → ℝ) → (J → ℝ) → ℝ) : Prop :=
  IsBiquadratic F ∧ ∀ x y, 0 ≤ F x y

/-- In a decomposition of an extremal form inside the cone,
both components are nonnegative multiples of that form. -/
def BiquadraticExtremal (F : (I → ℝ) → (J → ℝ) → ℝ) : Prop :=
  BiquadraticNonnegative F ∧
    ∀ G H, BiquadraticNonnegative G → BiquadraticNonnegative H → F = G + H →
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ G = s • F ∧ H = t • F

/-- The scaling of the first input used in Eq. (8). -/
def rescale (a : I → ℝ) (F : (I → ℝ) → (J → ℝ) → ℝ) : (I → ℝ) → (J → ℝ) → ℝ :=
  fun x y => F (fun i => a i * x i) y

/-- Coordinate rescaling preserves the biquadratic nonnegative cone. -/
theorem biquadraticNonnegative_rescale (a : I → ℝ)
    {F : (I → ℝ) → (J → ℝ) → ℝ} (hF : BiquadraticNonnegative F) :
    BiquadraticNonnegative (rescale a F) := by
  refine ⟨?_, fun x y => hF.2 _ _⟩
  obtain ⟨T, hT⟩ := hF.1
  refine ⟨fun i j k l => T i j k l * a i * a j, fun x y => ?_⟩
  rw [rescale, hT]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring

omit [Fintype I] [Fintype J] in
private theorem rescale_inverse (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    (F : (I → ℝ) → (J → ℝ) → ℝ) : rescale (fun i => (a i)⁻¹) (rescale a F) = F := by
  funext x y
  unfold rescale
  congr 1
  funext i
  rw [← mul_assoc, mul_inv_cancel₀ (ha i), one_mul]

omit [Fintype I] [Fintype J] in
private theorem rescale_after_inverse (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    (F : (I → ℝ) → (J → ℝ) → ℝ) : rescale a (rescale (fun i => (a i)⁻¹) F) = F := by
  funext x y
  unfold rescale
  congr 1
  funext i
  rw [← mul_assoc, inv_mul_cancel₀ (ha i), one_mul]

private theorem extremal_rescale (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    {F : (I → ℝ) → (J → ℝ) → ℝ} (hF : BiquadraticExtremal F) :
    BiquadraticExtremal (rescale a F) := by
  refine ⟨biquadraticNonnegative_rescale a hF.1, ?_⟩
  intro G H hG hH hd
  let b := fun i => (a i)⁻¹
  have hinv : F = rescale b G + rescale b H := by
    rw [← rescale_inverse a ha F, hd]
    rfl
  obtain ⟨s, t, hs, ht, hst, hg, hh⟩ :=
    hF.2 _ _ (biquadraticNonnegative_rescale b hG) (biquadraticNonnegative_rescale b hH) hinv
  refine ⟨s, t, hs, ht, hst, ?_, ?_⟩
  · rw [← rescale_after_inverse a ha G, show rescale (fun i => (a i)⁻¹) G = s • F from hg]
    rfl
  · rw [← rescale_after_inverse a ha H, show rescale (fun i => (a i)⁻¹) H = t • F from hh]
    rfl

/-- Eq. (8) preserves and reflects extremality for every invertible
coordinate rescaling. -/
theorem biquadraticExtremal_rescale_iff (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    (F : (I → ℝ) → (J → ℝ) → ℝ) :
    BiquadraticExtremal (rescale a F) ↔ BiquadraticExtremal F := by
  constructor
  · intro h
    have hh := extremal_rescale (fun i => (a i)⁻¹) (fun i => inv_ne_zero (ha i)) h
    rwa [rescale_inverse a ha] at hh
  · exact extremal_rescale a ha

end QatlibQuantumEntanglement.Papers.ChoiExtremal11
