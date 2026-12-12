module

public import QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasisPpt
public import QatlibQuantumEntanglement.Papers.MubWit15.FourQubitMixture

/-!
# PPT conditions for the four-qubit MUB-diagonal state

The seven partial transposes give the four-weight blocks in Eqs. (7)–(14)
of [AghayarEtAl2015]. Equation (44) satisfies all seven conditions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubWit15

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.ComplementaryBasis

/-- The seven cuts in Eqs. (8)–(14). -/
inductive Cut
  | A | B | C | D | AB | AC | AD

private def flipBit : Bool ≃ Bool := Bool.involutive_not.toPerm

private def flipTwo : (Bool × Bool) ≃ (Bool × Bool) :=
  Equiv.prodCongr flipBit flipBit

private theorem flipTwo_involutive : Function.Involutive flipTwo := by
  rintro ⟨x, y⟩
  simp [flipTwo, flipBit, Function.Involutive.toPerm]

private theorem flipTriple_involutive : Function.Involutive flipTriple := by
  rintro ⟨x, y, z⟩
  simp [flipTriple]

/-- The low computational labels with C grouped first. -/
def cFirst : Bool × (Bool × Bool) ≃ Bool × Bool × Bool where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv p := by rfl
  right_inv p := by rfl

/-- The low computational labels with D grouped first. -/
def dFirst : Bool × (Bool × Bool) ≃ Bool × Bool × Bool where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv p := by rfl
  right_inv p := by rfl

/-- The low computational labels with C and D grouped first. -/
def groupCD : (Bool × Bool) × Bool ≃ Bool × Bool × Bool where
  toFun p := (p.2, p.1.1, p.1.2)
  invFun p := ((p.2.1, p.2.2), p.1)
  left_inv p := by rfl
  right_inv p := by rfl

/-- The low computational labels with B and D grouped first. -/
def groupBD : (Bool × Bool) × Bool ≃ Bool × Bool × Bool where
  toFun p := (p.1.1, p.2, p.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv p := by rfl
  right_inv p := by rfl

/-- Partial transpose in the computational basis for each cut. For the
three cuts containing A and one low leg, transposing the complementary
two legs followed by total transposition gives the specified operation. -/
def fourQubitPartialTranspose (cut : Cut)
    (X : Matrix (Bool × (Bool × Bool × Bool)) (Bool × (Bool × Bool × Bool)) ℂ) :
    Matrix (Bool × (Bool × Bool × Bool)) (Bool × (Bool × Bool × Bool)) ℂ :=
  match cut with
  | .A => partialTransposeRef X
  | .B => partialTransposeLowLeft X
  | .C => partialTransposeOnLow cFirst X
  | .D => partialTransposeOnLow dFirst X
  | .AB => (partialTransposeOnLow groupCD X)ᵀ
  | .AC => (partialTransposeOnLow groupBD X)ᵀ
  | .AD => (partialTransposeOnLow (Equiv.prodAssoc Bool Bool Bool) X)ᵀ

/-- The other complementary-pair label in the four-weight constraints
for each cut in Eqs. (8)–(14). -/
def cutPartner (cut : Cut) (p : Bool × Bool × Bool) : Bool × Bool × Bool :=
  match cut with
  | .A => (!p.1, !p.2.1, !p.2.2)
  | .B => (!p.1, p.2.1, p.2.2)
  | .C => (p.1, !p.2.1, p.2.2)
  | .D => (p.1, p.2.1, !p.2.2)
  | .AB => (p.1, !p.2.1, !p.2.2)
  | .AC => (!p.1, p.2.1, !p.2.2)
  | .AD => (!p.1, !p.2.1, p.2.2)

private theorem cutPartner_involutive (cut : Cut) : Function.Involutive (cutPartner cut) := by
  rintro ⟨x, y, z⟩
  cases cut <;> simp [cutPartner]

private theorem transpose_weight_bound (cut : Cut) (w : (Bool × Bool × Bool) → Bool → ℝ) :
    (fourQubitPartialTranspose cut (fourQubitMixture w)).PosSemidef ↔
      ∀ p, |w (cutPartner cut p) false - w (cutPartner cut p) true| ≤
        w p false + w p true := by
  cases cut
  · exact partialTranspose_mixture_posSemidef_iff flipTriple flipTriple_involutive w
  · apply (partialTransposeLowLeft_mixture_posSemidef_iff
      flipBit Bool.involutive_not flipTwo w).trans
    constructor
    · intro h
      rintro ⟨x, y⟩
      exact h x y
    · intro h x y
      exact h (x, y)
  · exact partialTransposeOnLow_mixture_posSemidef_iff
      cFirst flipTriple flipBit Bool.involutive_not flipTwo (fun _ => rfl) w
  · exact partialTransposeOnLow_mixture_posSemidef_iff
      dFirst flipTriple flipBit Bool.involutive_not flipTwo (fun _ => rfl) w
  · rw [fourQubitPartialTranspose, posSemidef_transpose_iff]
    exact partialTransposeOnLow_mixture_posSemidef_iff
        groupCD flipTriple flipTwo flipTwo_involutive flipBit (fun _ => rfl) w
  · rw [fourQubitPartialTranspose, posSemidef_transpose_iff]
    exact partialTransposeOnLow_mixture_posSemidef_iff
        groupBD flipTriple flipTwo flipTwo_involutive flipBit (fun _ => rfl) w
  · rw [fourQubitPartialTranspose, posSemidef_transpose_iff]
    exact partialTransposeOnLow_mixture_posSemidef_iff
        (Equiv.prodAssoc Bool Bool Bool) flipTriple flipTwo flipTwo_involutive flipBit
        (fun _ => rfl) w

/-- The four inequalities in Eq. (7) on two complementary sign pairs. -/
def WeightBlock (a b c d : ℝ) : Prop :=
  0 ≤ a + b + c - d ∧ 0 ≤ a + b - c + d ∧
    0 ≤ a - b + c + d ∧ 0 ≤ -a + b + c + d

private theorem weightBlock_iff (a b c d : ℝ) :
    WeightBlock a b c d ↔ |c - d| ≤ a + b ∧ |a - b| ≤ c + d := by
  unfold WeightBlock
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For each of the seven cuts, positive partial transpose is equivalent
to Eq. (7) on all the pairs of labels linked by that cut. -/
theorem fourQubitPartialTranspose_posSemidef_iff (cut : Cut)
    (w : (Bool × Bool × Bool) → Bool → ℝ) :
    (fourQubitPartialTranspose cut (fourQubitMixture w)).PosSemidef ↔
      ∀ p, WeightBlock (w p false) (w p true)
        (w (cutPartner cut p) false) (w (cutPartner cut p) true) := by
  rw [transpose_weight_bound]
  constructor
  · intro h p
    apply (weightBlock_iff _ _ _ _).mpr
    exact ⟨h p, by simpa only [cutPartner_involutive cut p] using h (cutPartner cut p)⟩
  · intro h p
    exact ((weightBlock_iff _ _ _ _).mp (h p)).1

/-- The low computational bits of the paper's weight pair i, which
has original one-based weight indices 2i + 1 and 2i + 2. -/
def sourcePairLabel (i : Fin 8) : Bool × Bool × Bool :=
  (i.val / 4 == 1, i.val / 2 % 2 == 1, i.val % 2 == 1)

/-- The four sets of pairs in each of Eqs. (8)–(14), numbered from zero. -/
def equationPairs (cut : Cut) : Fin 4 → Fin 8 × Fin 8 :=
  match cut with
  | .A => ![(0, 7), (1, 6), (2, 5), (3, 4)]
  | .B => ![(0, 4), (1, 5), (2, 6), (3, 7)]
  | .C => ![(0, 2), (1, 3), (4, 6), (5, 7)]
  | .D => ![(0, 1), (2, 3), (4, 5), (6, 7)]
  | .AB => ![(0, 3), (1, 2), (4, 7), (5, 6)]
  | .AC => ![(0, 5), (1, 4), (2, 7), (3, 6)]
  | .AD => ![(0, 6), (1, 7), (2, 4), (3, 5)]

private theorem equationPairs_partner (cut : Cut) : ∀ i : Fin 4,
    cutPartner cut (sourcePairLabel (equationPairs cut i).1) =
      sourcePairLabel (equationPairs cut i).2 := by
  cases cut <;> decide

private theorem equationPairs_cover (cut : Cut) : ∀ p : Bool × Bool × Bool, ∃ i : Fin 4,
    p = sourcePairLabel (equationPairs cut i).1 ∨
      p = sourcePairLabel (equationPairs cut i).2 := by
  cases cut <;> decide

/-- The numbered forms of Eqs. (7)–(14) characterize positivity of each
partial transpose, with four sets of four inequalities per cut. -/
theorem fourQubitPartialTranspose_publishedWeights_iff (cut : Cut)
    (w : (Bool × Bool × Bool) → Bool → ℝ) :
    (fourQubitPartialTranspose cut (fourQubitMixture w)).PosSemidef ↔
      ∀ i : Fin 4,
        let a := sourcePairLabel (equationPairs cut i).1
        let b := sourcePairLabel (equationPairs cut i).2
        WeightBlock (w a false) (w a true) (w b false) (w b true) := by
  rw [fourQubitPartialTranspose_posSemidef_iff]
  constructor
  · intro h i
    change WeightBlock (w _ false) (w _ true) (w _ false) (w _ true)
    rw [← equationPairs_partner cut i]
    exact h _
  · intro h p
    obtain ⟨i, hi | hi⟩ := equationPairs_cover cut p
    · rw [hi, equationPairs_partner cut i]
      exact h i
    · have hs := h i
      dsimp only at hs
      rw [← equationPairs_partner cut i] at hi hs
      rw [hi, cutPartner_involutive cut]
      rw [weightBlock_iff] at hs ⊢
      exact hs.symm

/-- The sixteen weights in the PPT example of Eq. (44). -/
noncomputable def exampleWeights (p : Bool × Bool × Bool) (s : Bool) : ℝ :=
  if p.1 then if s = (p.2.1 && p.2.2) then 1 / 8 else 0 else 1 / 16

private theorem exampleWeights_nonneg (p : Bool × Bool × Bool) (s : Bool) :
    0 ≤ exampleWeights p s := by
  unfold exampleWeights
  split <;> norm_num
  split <;> norm_num

/-- Every complementary pair has total weight 1 / 8 in Eq. (44). -/
theorem exampleWeights_pairSum (p : Bool × Bool × Bool) :
    exampleWeights p false + exampleWeights p true = 1 / 8 := by
  rcases p with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> norm_num [exampleWeights]

private theorem exampleWeights_absDiff (p : Bool × Bool × Bool) :
    |exampleWeights p false - exampleWeights p true| ≤ 1 / 8 := by
  rcases p with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> norm_num [exampleWeights, abs_of_nonneg, abs_of_nonpos]

/-- The state of Eq. (44) is positive semidefinite, of trace one, and
positive under every partial transpose in Eqs. (8)–(14). -/
theorem eq44_density_ppt :
    (fourQubitMixture exampleWeights).PosSemidef ∧
      (fourQubitMixture exampleWeights).trace = 1 ∧
      ∀ cut, (fourQubitPartialTranspose cut (fourQubitMixture exampleWeights)).PosSemidef := by
  constructor
  · exact (mixture_posSemidef_iff flipTriple exampleWeights).mpr exampleWeights_nonneg
  constructor
  · rw [fourQubitMixture, mixture_trace]
    suffices h : (∑ p : Bool × Bool × Bool, ∑ s, exampleWeights p s) = 1 by exact_mod_cast h
    have hsum (p : Bool × Bool × Bool) : (∑ s, exampleWeights p s) = 1 / 8 := by
      rw [Fintype.sum_bool, add_comm, exampleWeights_pairSum]
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · intro cut
    rw [transpose_weight_bound]
    intro p
    rw [exampleWeights_pairSum]
    exact exampleWeights_absDiff (cutPartner cut p)

end QatlibQuantumEntanglement.Papers.MubWit15
