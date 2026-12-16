module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# Partial transposes of complementary-pair mixtures

A partial transpose permutes the off-diagonal differences of the two
weights in each computational basis pair. Positive semidefiniteness
reduces to two inequalities per pair.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

open Matrix
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first and second indices in one complementary computational-basis pair. -/
def pairIndex (e : ι ≃ ι) (a : ι) (b : Bool) : Bool × ι :=
  if b then (true, e a) else (false, a)

omit [Fintype ι] in
private theorem vector_pairIndex (e : ι ≃ ι) (a i : ι) (s b : Bool) :
    vector e i s (pairIndex e a b) =
      if i = a then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if b && s then -1 else 1) else 0 := by
  by_cases h : i = a
  · subst i
    cases b <;> cases s <;> simp [pairIndex, vector]
  · have ha : a ≠ i := Ne.symm h
    cases b <;> cases s <;> simp [pairIndex, vector, h, ha]

/-- The two diagonal entries of a complementary pair are the half-sum of
its weights. Its two off-diagonal entries are the half-difference. -/
theorem mixture_pair_entry (e : ι ≃ ι) (w : ι → Bool → ℝ) (a : ι) (b c : Bool) :
    mixture e w (pairIndex e a b) (pairIndex e a c) =
      if b = c then (((w a false + w a true) / 2 : ℝ) : ℂ)
      else (((w a false - w a true) / 2 : ℝ) : ℂ) := by
  simp only [mixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProduct_apply,
    vector_pairIndex]
  rw [Fintype.sum_eq_single a]
  · let t : ℝ := (Real.sqrt 2)⁻¹
    have ht2 : t * t = 1 / 2 := by
      unfold t
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have htC : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      change ((t * t : ℝ) : ℂ) = _
      rw [ht2, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hstar : (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    simp only [Fintype.sum_bool]
    cases b <;> cases c <;>
      simp [hstar, map_neg, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub]
    all_goals
      first
      | linear_combination ((w a true : ℂ) + (w a false : ℂ)) * htC
      | linear_combination ((w a false : ℂ) - (w a true : ℂ)) * htC

  · intro i hi
    simp [hi]

open Qatlib.Foundations.PPTMatrix.OperatorCones

omit [Fintype ι] [DecidableEq ι] in
private theorem of_involutive_symm (e : ι ≃ ι) (he : Function.Involutive e) (a : ι) :
    e.symm a = e a := by
  apply e.injective
  rw [e.apply_symm_apply, he]

/-- Partial transposition of the distinguished bit preserves the
two-by-two blocks. It replaces the off-diagonal weight difference of
pair `a` by the corresponding difference of pair `e a`. -/
theorem partialTranspose_mixture_pair (e : ι ≃ ι) (he : Function.Involutive e)
    (w : ι → Bool → ℝ) (a : ι) (b c : Bool) :
    partialTransposeRef (mixture e w) (pairIndex e a b) (pairIndex e a c) =
      if b = c then (((w a false + w a true) / 2 : ℝ) : ℂ)
      else (((w (e a) false - w (e a) true) / 2 : ℝ) : ℂ) := by
  cases b <;> cases c
  · exact mixture_pair_entry e w a false false
  · simpa [partialTransposeRef, pairIndex, he a] using mixture_pair_entry e w (e a) true false
  · simpa [partialTransposeRef, pairIndex, he a] using mixture_pair_entry e w (e a) false true
  · exact mixture_pair_entry e w a true true

/-- Entries connecting two distinct complementary pairs stay zero after
partial transposition on the distinguished bit. -/
private theorem partialTranspose_mixture_off_pair (e : ι ≃ ι) (he : Function.Involutive e)
    (w : ι → Bool → ℝ) (a a' : ι) (h : a ≠ a') (b c : Bool) :
    partialTransposeRef (mixture e w) (pairIndex e a b) (pairIndex e a' c) = 0 := by
  unfold partialTransposeRef
  cases b <;> cases c <;>
    apply mixture_apply_eq_zero <;>
    simp [pairIndex, partner, of_involutive_symm e he, he a, h, Ne.symm h]

private theorem mixture_off_pair (e : ι ≃ ι) (w : ι → Bool → ℝ)
    (a a' : ι) (h : a ≠ a') (b c : Bool) :
    mixture e w (pairIndex e a b) (pairIndex e a' c) = 0 := by
  cases b <;> cases c <;>
    apply mixture_apply_eq_zero <;>
    simp [pairIndex, partner, h, Ne.symm h]

omit [Fintype ι] [DecidableEq ι] in
private def pairEquiv (e : ι ≃ ι) : (ι × Bool) ≃ (Bool × ι) where
  toFun x := pairIndex e x.1 x.2
  invFun p := if p.1 then (e.symm p.2, true) else (p.2, false)
  left_inv := by rintro ⟨a, b⟩; cases b <;> simp [pairIndex]
  right_inv := by rintro ⟨b, a⟩; cases b <;> simp [pairIndex]

omit [Fintype ι] [DecidableEq ι] in
private theorem pairIndex_surjective (e : ι ≃ ι) :
    Function.Surjective (fun x : ι × Bool => pairIndex e x.1 x.2) :=
  (pairEquiv e).surjective

/-- The trace is the sum of the weights in the complementary-pair basis. -/
theorem mixture_trace (e : ι ≃ ι) (w : ι → Bool → ℝ) :
    (mixture e w).trace = ((∑ a, ∑ s, w a s : ℝ) : ℂ) := by
  unfold Matrix.trace
  rw [← Equiv.sum_comp (pairEquiv e), Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b, mixture e w (pairIndex e a b) (pairIndex e a b)) = _
  simp only [mixture_pair_entry, ite_true, Fintype.sum_bool]
  push_cast
  ring

/-- The complementary-pair projector mixture is positive exactly when
all of its weights are nonnegative. -/
theorem mixture_posSemidef_iff (e : ι ≃ ι) (w : ι → Bool → ℝ) :
    (mixture e w).PosSemidef ↔ ∀ a s, 0 ≤ w a s := by
  constructor
  · intro h a s
    let v : Bool → ℂ := fun b => if b && s then -1 else 1
    have hq := (h.submatrix (pairIndex e a)).dotProduct_mulVec_nonneg v
    have hval :
        star v ⬝ᵥ ((mixture e w).submatrix (pairIndex e a) (pairIndex e a) *ᵥ v) =
          ((2 * w a s : ℝ) : ℂ) := by
      cases s <;>
        simp [dotProduct, mulVec, v, submatrix_apply, mixture_pair_entry,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;>
        ring
    rw [hval, Complex.zero_le_real] at hq
    linarith
  · intro h
    unfold mixture
    refine posSemidef_sum _ fun a _ => posSemidef_sum _ fun s _ => ?_
    exact (outerProduct_posSemidef (vector e a s)).smul (Complex.zero_le_real.mpr (h a s))

private noncomputable def transposedWeights (shift : ι → ι) (w : ι → Bool → ℝ) :
    ι → Bool → ℝ :=
  fun a s => (w a false + w a true +
    (if s then -(w (shift a) false - w (shift a) true) else w (shift a) false - w (shift a) true)) / 2

private theorem partialTranspose_mixture (e : ι ≃ ι) (he : Function.Involutive e)
    (w : ι → Bool → ℝ) :
    partialTransposeRef (mixture e w) = mixture e (transposedWeights e w) := by
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := pairIndex_surjective e p
  obtain ⟨⟨a', c⟩, rfl⟩ := pairIndex_surjective e q
  change partialTransposeRef (mixture e w) (pairIndex e a b) (pairIndex e a' c) =
    mixture e (transposedWeights e w) (pairIndex e a b) (pairIndex e a' c)
  by_cases h : a = a'
  · subst a'
    rw [partialTranspose_mixture_pair e he, mixture_pair_entry]
    by_cases hbc : b = c <;>
      simp [hbc, transposedWeights, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub] <;> ring
  · rw [partialTranspose_mixture_off_pair e he w a a' h b c, mixture_off_pair e _ a a' h]

omit [Fintype ι] [DecidableEq ι] in
private theorem transposedWeights_nonneg_iff (shift : ι → ι) (w : ι → Bool → ℝ) :
    (∀ a s, 0 ≤ transposedWeights shift w a s) ↔
      ∀ a, |w (shift a) false - w (shift a) true| ≤ w a false + w a true := by
  constructor
  · intro h a
    have hplus := h a false
    have hminus := h a true
    rw [abs_le]
    simp only [transposedWeights, Bool.false_eq_true, ite_false, ite_true] at hplus hminus
    constructor <;> linarith
  · intro h a s
    obtain ⟨hlo, hhi⟩ := abs_le.mp (h a)
    cases s <;> simp [transposedWeights] <;> linarith

/-- Positivity after transposing the first factor is equivalent to the
two bounds on the off-diagonal weight difference in each pair. -/
theorem partialTranspose_mixture_posSemidef_iff (e : ι ≃ ι) (he : Function.Involutive e)
    (w : ι → Bool → ℝ) :
    (partialTransposeRef (mixture e w)).PosSemidef ↔
      ∀ a, |w (e a) false - w (e a) true| ≤ w a false + w a true := by
  rw [partialTranspose_mixture e he, mixture_posSemidef_iff]
  exact transposedWeights_nonneg_iff e w

section Relabel

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype ι] [Fintype σ] in
private theorem vector_relabel (e : ι ≃ ι) (f : σ ≃ σ) (r : σ ≃ ι)
    (hr : ∀ a, r (f a) = e (r a)) (a : σ) (s : Bool) (p : Bool × σ) :
    vector e (r a) s (Equiv.prodCongr (Equiv.refl Bool) r p) = vector f a s p := by
  rcases p with ⟨b, x⟩
  simp [vector, ← hr]

/-- Relabeling low computational basis indices transports the
complementary-pair matrix and its weights together. -/
theorem mixture_submatrix (e : ι ≃ ι) (f : σ ≃ σ) (r : σ ≃ ι)
    (hr : ∀ a, r (f a) = e (r a)) (w : ι → Bool → ℝ) :
    (mixture e w).submatrix (Equiv.prodCongr (Equiv.refl Bool) r)
        (Equiv.prodCongr (Equiv.refl Bool) r) = mixture f (fun a => w (r a)) := by
  ext p q
  simp only [submatrix_apply, mixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    outerProduct_apply]
  rw [← Equiv.sum_comp r]
  simp only [vector_relabel e f r hr]

end Relabel

section LowLeft

variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Exchange the first low label between the row and the column. The
distinguished bit and the second low label keep their original positions. -/
def partialTransposeLowLeft (X : Matrix (Bool × (κ × τ)) (Bool × (κ × τ)) ℂ) :
    Matrix (Bool × (κ × τ)) (Bool × (κ × τ)) ℂ :=
  of fun p q => X (p.1, q.2.1, p.2.2) (q.1, p.2.1, q.2.2)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
/-- The low-factor transpose is the library partial transpose after
reordering the computational basis to put that factor first. -/
theorem partialTransposeLowLeft_submatrix
    (X : Matrix (Bool × (κ × τ)) (Bool × (κ × τ)) ℂ) :
    let r : κ × (Bool × τ) ≃ Bool × (κ × τ) :=
      ((Equiv.prodAssoc κ Bool τ).symm.trans
        (Equiv.prodCongr (Equiv.prodComm κ Bool) (Equiv.refl τ))).trans
          (Equiv.prodAssoc Bool κ τ)
    (partialTransposeLowLeft X).submatrix r r =
      partialTransposeRef (X.submatrix r r) := by
  rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
private theorem partialTransposeLowLeft_pair_apply (f : κ ≃ κ) (hf : Function.Involutive f)
    (g : τ ≃ τ) (X : Matrix (Bool × (κ × τ)) (Bool × (κ × τ)) ℂ)
    (x x' : κ) (y y' : τ) (b c : Bool) :
    partialTransposeLowLeft X (pairIndex (Equiv.prodCongr f g) (x, y) b)
        (pairIndex (Equiv.prodCongr f g) (x', y') c) =
      X (pairIndex (Equiv.prodCongr f g) ((if b = c then x' else f x'), y) b)
        (pairIndex (Equiv.prodCongr f g) ((if b = c then x else f x), y') c) := by
  cases b <;> cases c <;> simp [partialTransposeLowLeft, pairIndex, hf x, hf x']

private theorem partialTransposeLowLeft_mixture (f : κ ≃ κ) (hf : Function.Involutive f)
    (g : τ ≃ τ) (w : κ × τ → Bool → ℝ) :
    partialTransposeLowLeft (mixture (Equiv.prodCongr f g) w) =
      mixture (Equiv.prodCongr f g) (transposedWeights (fun a => (f a.1, a.2)) w) := by
  ext p q
  obtain ⟨⟨⟨x, y⟩, b⟩, rfl⟩ := pairIndex_surjective (Equiv.prodCongr f g) p
  obtain ⟨⟨⟨x', y'⟩, c⟩, rfl⟩ := pairIndex_surjective (Equiv.prodCongr f g) q
  rw [partialTransposeLowLeft_pair_apply f hf]
  by_cases h : (x, y) = (x', y')
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [mixture_pair_entry, mixture_pair_entry]
    by_cases hbc : b = c <;>
      simp [hbc, transposedWeights, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub] <;> ring
  · have h' : ((if b = c then x' else f x'), y) ≠ ((if b = c then x else f x), y') := by
      intro hh
      obtain ⟨hx, hy⟩ := Prod.mk.inj hh
      apply h
      exact Prod.ext (by split at hx <;> first | exact hx.symm | exact (f.injective hx).symm) hy
    rw [mixture_off_pair _ _ _ _ h', mixture_off_pair _ _ _ _ h]

/-- Transposing the first low factor exchanges off-diagonal weight
differences under that factor's involution. -/
theorem partialTransposeLowLeft_mixture_posSemidef_iff
    (f : κ ≃ κ) (hf : Function.Involutive f) (g : τ ≃ τ) (w : κ × τ → Bool → ℝ) :
    (partialTransposeLowLeft (mixture (Equiv.prodCongr f g) w)).PosSemidef ↔
      ∀ x y, |w (f x, y) false - w (f x, y) true| ≤ w (x, y) false + w (x, y) true := by
  rw [partialTransposeLowLeft_mixture f hf, mixture_posSemidef_iff, transposedWeights_nonneg_iff]
  exact Prod.forall

end LowLeft

section RelabeledCut

variable {κ τ : Type*}

/-- Transpose the low-subsystem factor brought to the left by the given
basis identification and return to the original computational order. -/
def partialTransposeOnLow (r : κ × τ ≃ ι) (X : Matrix (Bool × ι) (Bool × ι) ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  let labels := Equiv.prodCongr (Equiv.refl Bool) r
  (partialTransposeLowLeft (X.submatrix labels labels)).submatrix labels.symm labels.symm

variable [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- The weight criterion after transposing a specified group of the low
tensor factors, expressed in terms of the original pair labels. -/
theorem partialTransposeOnLow_mixture_posSemidef_iff
    (r : κ × τ ≃ ι) (e : ι ≃ ι) (f : κ ≃ κ) (hf : Function.Involutive f)
    (g : τ ≃ τ) (hr : ∀ a, r (Equiv.prodCongr f g a) = e (r a)) (w : ι → Bool → ℝ) :
    (partialTransposeOnLow r (mixture e w)).PosSemidef ↔
      ∀ p,
        let q := r (f (r.symm p).1, (r.symm p).2)
        |w q false - w q true| ≤ w p false + w p true := by
  unfold partialTransposeOnLow
  rw [Matrix.posSemidef_submatrix_equiv, mixture_submatrix e (Equiv.prodCongr f g) r hr,
    partialTransposeLowLeft_mixture_posSemidef_iff f hf g]
  constructor
  · intro h p
    simpa using h (r.symm p).1 (r.symm p).2
  · intro h x y
    simpa using h (r (x, y))

end RelabeledCut

end QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis
