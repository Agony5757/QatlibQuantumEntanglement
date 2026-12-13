module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Endpoint independence in a one-classical-source network

ArXiv:2105.09325v2, Eq. (3) and the nonconvexity example following it.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullNetwork21

/-- Finite one-classical-source table. The other source has a bipartite
response with a marginal independent of the classical-source label. -/
noncomputable def mixedSource {A B C L : Type*} [Fintype L]
    (p : L → ℝ) (left : A → L → ℝ) (right : B → C → L → ℝ)
    (a : A) (b : B) (c : C) : ℝ := ∑ i, p i * left a i * right b c i

/-- After the central outcome is discarded, the two endpoint outcome
weights factor in any such finite independent-source model. -/
theorem endpoints_factorize {A B C L : Type*} [Fintype B] [Fintype L]
    (p : L → ℝ) (left : A → L → ℝ) (right : B → C → L → ℝ) (r : C → ℝ)
    (h : ∀ c i, ∑ b, right b c i = r c) (a : A) (c : C) :
    (∑ b, mixedSource p left right a b c) = (∑ i, p i * left a i) * r c := by
  unfold mixedSource
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, Finset.sum_mul]

/-- One of the two perfectly correlated deterministic triples of the example. -/
noncomputable def constantOutputs (k a b c : Bool) : ℝ :=
  if a = k ∧ b = k ∧ c = k then 1 else 0

/-- Each deterministic triple is itself realized with a single classical
label and a deterministic two-party response on the other source. -/
theorem constant_source (k a b c : Bool) :
    constantOutputs k a b c =
      mixedSource (fun _ : Unit => 1)
        (fun a _ => if a = k then 1 else 0)
        (fun b c _ => if b = k ∧ c = k then 1 else 0) a b c := by
  cases k <;> cases a <;> cases b <;> cases c <;> norm_num [constantOutputs, mixedSource]

/-- Each deterministic table independently factors at the endpoints. -/
theorem constant_endpoints (k a c : Bool) :
    (∑ b, constantOutputs k a b c) =
    (if a = k then 1 else 0) * (if c = k then 1 else 0) := by
  cases k <;> cases a <;> cases c <;> norm_num [constantOutputs]

/-- The uniform mixture has both endpoint marginals one half but joint
mass one half at the common positive outcome. -/
theorem mixture_endpoint_values :
    let p := fun a b c => (constantOutputs false a b c + constantOutputs true a b c) / 2
    (∑ b, p true b true) = 1/2 ∧
    (∑ b, ∑ c, p true b c) = 1/2 ∧ (∑ a, ∑ b, p a b true) = 1/2 := by
  norm_num [constantOutputs]

/-- The uniform mixture fails endpoint independence even though both
deterministic tables in it have independent endpoint outcomes. -/
theorem mixture_endpoint_gap :
    let p := fun a b c => (constantOutputs false a b c + constantOutputs true a b c) / 2
    (∑ b, p true b true) ≠ (∑ b, ∑ c, p true b c) * (∑ a, ∑ b, p a b true) := by
  obtain ⟨hj, ha, hc⟩ := mixture_endpoint_values
  dsimp at *
  rw [hj, ha, hc]
  norm_num

end QatlibQuantumEntanglement.Papers.FullNetwork21
