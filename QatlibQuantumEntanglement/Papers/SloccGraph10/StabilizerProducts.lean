module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Decide
import Mathlib.Tactic.NormNum

/-!
# Finite stabilizer products and character sums

ArXiv:0911.4517v2. Pauli phases are elements of `Fin 4`, representing powers of `i`.
This gives decidable evidence for the printed three- and five-qubit products.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SloccGraph10

/-- Single-qubit Pauli labels. -/
inductive Pauli | I | X | Y | Z deriving DecidableEq

/-- Phase exponent modulo four. -/
abbrev Phase := Fin 4

/-- Pauli multiplication with phase `i^k`. -/
def pmul : Pauli → Pauli → Phase × Pauli
  | .I, x => (0, x)
  | x, .I => (0, x)
  | .X, .X | .Y, .Y | .Z, .Z => (0, .I)
  | .X, .Y => (1, .Z)
  | .Y, .Z => (1, .X)
  | .Z, .X => (1, .Y)
  | .Y, .X => (3, .Z)
  | .Z, .Y => (3, .X)
  | .X, .Z => (3, .Y)

/-- Tensor product of equal-length Pauli strings, accumulating phase exponents. -/
def tensor (xs ys : List Pauli) : Phase × List Pauli :=
  (xs.zip ys).foldl (fun acc xy =>
    let r := pmul xy.1 xy.2
    (acc.1 + r.1, acc.2 ++ [r.2])) (0, [])

/-- Product of a nonempty list of Pauli strings. -/
def pauliProduct : List (List Pauli) → Phase × List Pauli
  | [] => (0, [])
  | g :: gs => gs.foldl (fun acc g' =>
      let r := tensor acc.2 g'
      (acc.1 + r.1, r.2)) (0, g)

/-- Three-cluster generator `XZI`. -/
def g1 : List Pauli := [.X, .Z, .I]
/-- Three-cluster generator `ZXZ`. -/
def g2 : List Pauli := [.Z, .X, .Z]
/-- Three-cluster generator `IZX`. -/
def g3 : List Pauli := [.I, .Z, .X]

/-- The first two nontrivial three-cluster products. -/
theorem cluster3_products_ab :
    tensor g1 g2 = (0, [.Y, .Y, .Z]) ∧ tensor g2 g3 = (0, [.Z, .Y, .Y]) := by
  native_decide

/-- The remaining two-qubit product is `XIX`. -/
theorem cluster3_product_ac : tensor g1 g3 = (0, [.X, .I, .X]) := by
  native_decide

/-- The three-generator product has the printed minus sign. -/
theorem cluster3_product_abc : pauliProduct [g1, g2, g3] = (2, [.Y, .X, .Y]) := by
  native_decide

/-- Five-cluster generators on five qubits. -/
def h1 : List Pauli := [.X, .Z, .I, .I, .I]
def h2 : List Pauli := [.Z, .X, .Z, .I, .I]
def h3 : List Pauli := [.I, .Z, .X, .Z, .I]
def h4 : List Pauli := [.I, .I, .Z, .X, .Z]
def h5 : List Pauli := [.I, .I, .I, .Z, .X]

/-- The four-generator product is `YXXYZ` with positive sign. -/
theorem cluster5_product_1234 : pauliProduct [h1, h2, h3, h4] = (0, [.Y, .X, .X, .Y, .Z]) := by
  native_decide

/-- The full product is `-YXXXY`. -/
theorem cluster5_product_12345 : pauliProduct [h1, h2, h3, h4, h5] = (2, [.Y, .X, .X, .X, .Y]) := by
  native_decide

/-- The alternative product is `YYIYY`. -/
theorem cluster5_product_1245 : pauliProduct [h1, h2, h4, h5] = (0, [.Y, .Y, .I, .Y, .Y]) := by
  native_decide

/-- All computational bit strings on three qubits. -/
def bitVectors : List (List Bool) :=
  [[false,false,false], [false,false,true], [false,true,false], [false,true,true],
   [true,false,false], [true,false,true], [true,true,false], [true,true,true]]

/-- Character sign `(-1)^(i dot j)` on bit strings. -/
def characterSign (i j : List Bool) : ℤ :=
  if ((i.zip j).filter (fun p => p.1 && p.2)).length % 2 = 0 then 1 else -1

/-- Character sum over the eight computational strings. -/
def characterSum (i : List Bool) : ℤ := (bitVectors.map (characterSign i)).sum

/-- The zero character sums to the stabilizer order `2^3`. -/
theorem characterSum_zero : characterSum [false, false, false] = 8 := by
  native_decide

/-- Each singleton character has zero sum. -/
theorem characterSum_singletons :
    characterSum [true, false, false] = 0 ∧
    characterSum [false, true, false] = 0 ∧
    characterSum [false, false, true] = 0 := by
  native_decide

/-- A mixed character also has zero sum. -/
theorem characterSum_mixed : characterSum [true, true, false] = 0 := by
  native_decide

/-- Applying a conjugated stabilizer to the transformed state fixes that state. -/
theorem conjugated_stabilizer {State Op : Type} (apply : Op → State → State)
    (S inv σ : Op) (g : State)
    (hinv : ∀ x, apply inv (apply S x) = x) (hσ : apply σ g = g) :
    apply S (apply σ (apply inv (apply S g))) = apply S g := by
  rw [hinv, hσ]

/-- The three single-target conditions in the three-cluster example are explicit. -/
theorem cluster3_single_target_count : [g1, g2, g3].length = 3 := by
  native_decide

end QatlibQuantumEntanglement.Papers.SloccGraph10
