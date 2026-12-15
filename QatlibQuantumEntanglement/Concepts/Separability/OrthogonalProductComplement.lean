module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.PPTSubtraction
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Normalized complements of orthogonal product families

An orthonormal product family gives a positive trace-one complement,
and its partial transpose is the complement of the partially conjugated
family at each product cut.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement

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

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq K] in
private theorem productColumns_mul_conjTranspose (a : K → A → ℂ) (b : K → B → ℂ) :
    productColumns a b * (productColumns a b)ᴴ = ∑ k, pureState (prodVec (a k) (b k)) := by
  ext i j
  simp [productColumns, prodVec, pureState, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply]

private theorem complement_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I K ℂ) (hM : Mᴴ * M = 1) : (1 - M * Mᴴ).PosSemidef := by
  let P := M * Mᴴ
  have hP : Pᴴ = P := by simp [P, conjTranspose_mul]
  have hP2 : P * P = P := by
    change (M * Mᴴ) * (M * Mᴴ) = M * Mᴴ
    calc
      _ = M * (Mᴴ * M) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = M * Mᴴ := by rw [hM, Matrix.mul_one]
  change (1 - P).PosSemidef
  have heq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP, sub_mul, mul_sub, mul_sub, hP2]
    simp
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq K] in
private theorem complement_partialTranspose (a : K → A → ℂ) (b : K → B → ℂ) :
    partialTransposeRef (complementState a b) = complementState (fun k => star (a k)) b := by
  have h :
      partialTransposeRef (∑ k, pureState (prodVec (a k) (b k))) =
        ∑ k, pureState (prodVec (star (a k)) (b k)) := by
    ext i j
    simp only [partialTransposeRef_apply, Matrix.sum_apply,
      ← partialTransposeRef_pureState_prodVec]
  ext i j
  have hone : partialTransposeRef (1 : Matrix (A × B) (A × B) ℂ) i j = (1 : Matrix (A × B) (A × B) ℂ) i j := by
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    simp only [partialTransposeRef_apply, Matrix.one_apply, Prod.mk.injEq]
    simp [eq_comm (a := c) (b := a)]
  simp only [complementState, Matrix.smul_apply, Matrix.sub_apply, partialTransposeRef_apply]
  rw [← partialTransposeRef_apply (1 : Matrix (A × B) (A × B) ℂ), hone]
  rw [← partialTransposeRef_apply (∑ k, pureState (prodVec (a k) (b k))), h]

omit [Fintype K] [DecidableEq A] [DecidableEq B] in
private theorem productColumns_partialConj_orthonormal (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1) :
    (productColumns (fun k => star (a k)) b)ᴴ * productColumns (fun k => star (a k)) b = 1 := by
  have gram (x : K → A → ℂ) (i j : K) :
      ((productColumns x b)ᴴ * productColumns x b) i j =
        (∑ u, star (x i u) * x j u) * (∑ v, star (b i v) * b j v) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productColumns, Fintype.sum_prod_type,
      star_mul, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  ext i j
  have h := congrFun (congrFun hab i) j
  rw [gram] at h ⊢
  simp only [Pi.star_apply, star_star]
  have hconj : (∑ u, a i u * star (a j u)) = star (∑ u, star (a i u) * a j u) := by
    simp [star_sum, star_mul, mul_comm]
  rw [hconj]
  by_cases hij : i = j
  · subst j
    have ha : star (∑ u, star (a i u) * a i u) = ∑ u, star (a i u) * a i u := by
      simp [star_sum, star_mul, mul_comm]
    rw [ha, h]
  · simp only [Matrix.one_apply, hij, ite_false] at h ⊢
    rcases mul_eq_zero.mp h with hA | hB
    · rw [hA, star_zero, zero_mul]
    · rw [hB, mul_zero]

/-- The normalized complement has unit trace and is positive before and after
transposing the reference factor of any supplied product cut. -/
theorem complementState_ppt_density (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1)
    (hdim : Fintype.card K < Fintype.card (A × B)) :
    (complementState a b).PosSemidef ∧ (complementState a b).trace = 1 ∧
      (partialTransposeRef (complementState a b)).PosSemidef := by
  have hpos : 0 < (Fintype.card (A × B) : ℝ) - Fintype.card K := by
    exact sub_pos.mpr (by exact_mod_cast hdim)
  have hscale : 0 ≤ ((Fintype.card (A × B) : ℂ) - Fintype.card K)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.zero_le_real]
    positivity
  have hpsd (a' : K → A → ℂ) (h : (productColumns a' b)ᴴ * productColumns a' b = 1) :
      (complementState a' b).PosSemidef := by
    rw [complementState, ← productColumns_mul_conjTranspose]
    exact (complement_posSemidef _ h).smul hscale
  refine ⟨hpsd a hab, ?_, ?_⟩
  · rw [complementState, ← productColumns_mul_conjTranspose, trace_smul, trace_sub,
      trace_mul_comm, hab, trace_one, trace_one, smul_eq_mul]
    apply inv_mul_cancel₀
    intro h
    have hreal := congrArg Complex.re h
    exact hpos.ne' (by simpa only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] using hreal)
  · rw [complement_partialTranspose]
    exact hpsd _ (productColumns_partialConj_orthonormal a b hab)

/-- The rank of the normalized complement is the ambient dimension minus
the number of orthonormal product columns. -/
theorem complementState_rank (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1)
    (hdim : Fintype.card K < Fintype.card (A × B)) :
    (complementState a b).rank = Fintype.card (A × B) - Fintype.card K := by
  let M := productColumns a b
  let Q : Matrix (A × B) (A × B) ℂ := 1 - M * Mᴴ
  have hM (v : K → ℂ) : Mᴴ *ᵥ (M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  have hMinj : Function.Injective M.mulVecLin := by
    intro v w h
    change M *ᵥ v = M *ᵥ w at h
    simpa only [hM] using congrArg (Mᴴ *ᵥ ·) h
  have hQ (v : A × B → ℂ) : Q *ᵥ v = v - M *ᵥ (Mᴴ *ᵥ v) := by
    simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hker : Q.mulVecLin.ker = LinearMap.range M.mulVecLin := by
    ext v
    constructor
    · intro hv
      have hz : Q *ᵥ v = 0 := hv
      exact ⟨Mᴴ *ᵥ v, (sub_eq_zero.mp ((hQ v).symm.trans hz)).symm⟩
    · rintro ⟨w, rfl⟩
      change Q *ᵥ (M *ᵥ w) = 0
      rw [hQ, hM, sub_self]
  have hdimQ := Q.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hMinj, Module.finrank_pi, Module.finrank_pi] at hdimQ
  have hscale : ((Fintype.card (A × B) : ℂ) - Fintype.card K)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    have hpos : 0 < (Fintype.card (A × B) : ℝ) - Fintype.card K :=
      sub_pos.mpr (by exact_mod_cast hdim)
    exact_mod_cast hpos.ne'
  rw [complementState, ← productColumns_mul_conjTranspose, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hscale)]
  exact Nat.eq_sub_of_add_eq hdimQ


private theorem pure_product_decomposition {X : Matrix (A × B) (A × B) ℂ}
    (h : IsSeparable X) :
    ∃ (n : ℕ) (u : Fin n × (A × B) → A → ℂ) (v : Fin n × (A × B) → B → ℂ),
      X = ∑ j, pureState (prodVec (u j) (v j)) := by
  classical
  obtain ⟨n, P, Q, hP, hQ, rfl⟩ := h
  choose C hC using fun i => CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hP i).nonneg
  choose D hD using fun i => CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hQ i).nonneg
  refine ⟨n, fun j a => C j.1 a j.2.1,
    fun j b => D j.1 b j.2.2, ?_⟩
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hCi : P i = C i * (C i)ᴴ := hC i
  have hDi : Q i = D i * (D i)ᴴ := hD i
  rw [hCi, hDi]
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.sum_apply, pureState, prodVec, Matrix.vecMulVec_apply,
    Pi.star_apply, star_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The complement is entangled across the supplied product cut whenever
unextendibility holds across that cut. -/
theorem complementState_not_separable (a : K → A → ℂ) (b : K → B → ℂ)
    (hab : (productColumns a b)ᴴ * productColumns a b = 1)
    (hdim : Fintype.card K < Fintype.card (A × B))
    (hu : ∀ u : A → ℂ, ∀ v : B → ℂ,
      (productColumns a b)ᴴ *ᵥ prodVec u v = 0 → prodVec u v = 0) :
    ¬ IsSeparable (complementState a b) := by
  classical
  intro hs
  obtain ⟨n, u, v, hsum⟩ := pure_product_decomposition hs
  let J := Fin n × (A × B)
  let M := productColumns a b
  have hAnn : Mᴴ * complementState a b = 0 := by
    change (productColumns a b)ᴴ * complementState a b = 0
    rw [complementState, ← productColumns_mul_conjTranspose, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hab, Matrix.one_mul, sub_self,
      smul_zero]
  let z (j : J) := Mᴴ *ᵥ prodVec (u j) (v j)
  have hsumZ : (∑ j, pureState (z j)) = 0 := by
    change (∑ j, pureState (Mᴴ *ᵥ prodVec (u j) (v j))) = 0
    rw [sum_pureState_mulVec, ← hsum, hAnn, Matrix.zero_mul]
  have hpsd (j : J) : (pureState (z j)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have ht : (∑ j, (pureState (z j)).trace.re) = 0 := by
    have h := congrArg (fun X : Matrix K K ℂ => X.trace.re) hsumZ
    simpa [Matrix.trace_sum, map_sum] using h
  have hl (j : J) : 0 ≤ (pureState (z j)).trace.re :=
    (Complex.le_def.mp (hpsd j).trace_nonneg).1
  have hz (j : J) : z j = 0 := by
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hl j).mp ht j (Finset.mem_univ j)
    have hi := (Complex.le_def.mp (hpsd j).trace_nonneg).2
    have hzero : (pureState (z j)).trace = 0 := Complex.ext hr hi.symm
    rw [pureState, Matrix.trace_vecMulVec, dotProduct_comm] at hzero
    exact dotProduct_star_self_eq_zero.mp hzero
  have hzero : complementState a b = 0 := by
    rw [hsum]
    apply Finset.sum_eq_zero
    intro j _
    simp [hu (u j) (v j) (hz j), pureState]
  have htOne := (complementState_ppt_density a b hab hdim).2.1
  rw [hzero, Matrix.trace_zero] at htOne
  exact zero_ne_one htOne

end QatlibQuantumEntanglement.Concepts.Separability.OrthogonalProductComplement
