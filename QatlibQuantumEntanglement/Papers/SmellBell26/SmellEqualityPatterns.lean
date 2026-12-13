module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Compressing bipartite equality patterns to m+1 labels

Faleiro et al., arXiv:2603.17030v1, Eq. (3), Corollary 1 and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SmellBell26

variable {X Y L M : Type*}

/-- The deterministic bipartite event records whether the observed
labels coincide. -/
def equalPattern (a : X → L) (b : Y → L) (x : X) (y : Y) : Prop :=
  a x = b y

/-- A common injective relabeling preserves the whole bipartite behavior. -/
theorem equalPattern_relabel (a : X → L) (b : Y → L) (f : L ↪ M) (x : X) (y : Y) :
    equalPattern (f ∘ a) (f ∘ b) x y ↔ equalPattern a b x y :=
  f.injective.eq_iff

/-- Each deterministic equality table can be realized using the left input
indices and one extra label. A label present on the left uses a chosen
representative index on both sides. All others use the extra label. -/
theorem equalPattern_compress (a : X → L) (b : Y → L) :
    ∃ a' : X → Option X, ∃ b' : Y → Option X,
      ∀ x y, equalPattern a' b' x y ↔ equalPattern a b x y := by
  classical
  let encode (o : L) : Option X :=
    if h : ∃ x, a x = o then some (Classical.choose h) else none
  refine ⟨encode ∘ a, encode ∘ b, ?_⟩
  intro x y
  change encode (a x) = encode (b y) ↔ a x = b y
  constructor
  · intro he
    have h₁ : ∃ z, a z = a x := ⟨x, rfl⟩
    by_cases h₂ : ∃ z, a z = b y
    · have h := Option.some.inj (by simpa [encode, h₁, h₂] using he :
        some (Classical.choose h₁) = some (Classical.choose h₂))
      rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, h]
    · simp [encode, h₁, h₂] at he
  · intro h
    rw [h]

/-- If the original label type contains at least m+1 labels, the entire
set of deterministic equality tables agrees with the compressed set. -/
theorem equalPattern_saturation [Fintype X] [Fintype L]
    (h : Fintype.card X + 1 ≤ Fintype.card L) (T : X → Y → Prop) :
    (∃ a : X → L, ∃ b : Y → L, ∀ x y, equalPattern a b x y ↔ T x y) ↔
    (∃ a : X → Option X, ∃ b : Y → Option X, ∀ x y, equalPattern a b x y ↔ T x y) := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨a', b', h'⟩ := equalPattern_compress a b
    exact ⟨a', b', fun x y => (h' x y).trans (hab x y)⟩
  · rintro ⟨a, b, hab⟩
    have hc : Fintype.card (Option X) ≤ Fintype.card L := by simpa using h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨f ∘ a, f ∘ b, fun x y => (equalPattern_relabel a b f x y).trans (hab x y)⟩

/-- The local equality probabilities from finite hidden-label weights. -/
noncomputable def probabilities {H : Type*} [Fintype H]
    (w : H → ℝ) (a : H → X → L) (b : H → Y → L) (x : X) (y : Y) : ℝ := by
  classical
  exact ∑ h, if equalPattern (a h) (b h) x y then w h else 0

private theorem probabilities_congr {H U V : Type*} [Fintype H] (w : H → ℝ)
    (a : H → X → U) (b : H → Y → U) (a' : H → X → V) (b' : H → Y → V)
    (hab : ∀ t x y, equalPattern (a' t) (b' t) x y ↔ equalPattern (a t) (b t) x y) :
    probabilities w a' b' = probabilities w a b := by
  classical
  funext x y
  unfold probabilities
  exact Finset.sum_congr rfl fun t _ => if_congr (hab t x y) rfl rfl

/-- The outcome compression leaves every finite mixture of local equality
tables unchanged with exactly the original hidden-label weights. -/
theorem probabilities_saturation {H : Type*} [Fintype H] [Fintype X] [Fintype L]
    (h : Fintype.card X + 1 ≤ Fintype.card L) (w : H → ℝ) (P : X → Y → ℝ) :
    (∃ a : H → X → L, ∃ b : H → Y → L, probabilities w a b = P) ↔
    (∃ a : H → X → Option X, ∃ b : H → Y → Option X, probabilities w a b = P) := by
  classical
  constructor
  · rintro ⟨a, b, hP⟩
    choose a' b' h' using fun t => equalPattern_compress (a t) (b t)
    exact ⟨a', b', (probabilities_congr w a b a' b' h').trans hP⟩
  · rintro ⟨a, b, hP⟩
    have hc : Fintype.card (Option X) ≤ Fintype.card L := by simpa using h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨fun t => f ∘ a t, fun t => f ∘ b t,
      (probabilities_congr w a b _ _ (fun t => equalPattern_relabel (a t) (b t) f)).trans hP⟩

end QatlibQuantumEntanglement.Papers.SmellBell26
