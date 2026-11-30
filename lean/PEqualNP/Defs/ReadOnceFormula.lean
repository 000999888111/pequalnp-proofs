import Mathlib.Data.Fintype.Pi

/-!
# Read-once monotone formulas and the AND-level count of a path

Definitions for the read-once law of the price of growing (on paper in house, read by a second
reader; not checked). A monotone formula on `n` variables is a binary tree whose leaves are
variable indices `Fin n` and whose inner nodes are AND or OR. It is read-once when every variable
labels exactly one leaf (so every variable of `Fin n` occurs: the baseline `n - 1` counts all
`n` of them).

For a variable `x`, `path φ x` lists the operations on the way from the leaf `x` to the root,
bottom first. `merge` fuses equal neighbouring operations (consecutive equal operations on the path
are one level of the flattened formula). `andAbove φ x` counts the AND levels of the merged path
strictly above the bottom level (the bottom level is the merged level just above the leaf `x`).

`Depends φ x`: flipping `x` changes the value at some point. `LowNonconst φ x`: the restriction
`x := 0` is not constant.

Every definition is computable, so small cases close by `decide`. Each is a definition, not a
result: to be read by a second reader for saying what its sentence says (MINDSET 0i (e)).
-/

namespace PEqualNP.ReadOnceFormula

/-- The operation of an inner node: AND or OR. -/
inductive Op where
  | and
  | or
  deriving DecidableEq, Repr

/-- A monotone formula on `n` variables: a leaf reads variable `i`; a node applies AND or OR to
two subformulas. No constants. -/
inductive Formula (n : ℕ) where
  | leaf (i : Fin n)
  | node (o : Op) (l r : Formula n)
  deriving DecidableEq, Repr

namespace Formula

variable {n : ℕ}

/-- The value of `φ` at the point `y`. -/
def eval : Formula n → (Fin n → Bool) → Bool
  | leaf i, y => y i
  | node Op.and l r, y => l.eval y && r.eval y
  | node Op.or l r, y => l.eval y || r.eval y

/-- The variables of the leaves of `φ`, left to right, with repetitions. -/
def leaves : Formula n → List (Fin n)
  | leaf i => [i]
  | node _ l r => l.leaves ++ r.leaves

/-- The operations on the path from the (first) leaf labelled `x` up to the root, bottom first.
Empty when `φ` is the leaf itself or when `x` labels no leaf. -/
def path : Formula n → Fin n → List Op
  | leaf _, _ => []
  | node o l r, x =>
      if x ∈ l.leaves then l.path x ++ [o]
      else if x ∈ r.leaves then r.path x ++ [o]
      else []

end Formula

/-- `φ` is read-once over `Fin n`: every variable labels exactly one leaf. -/
def ReadOnce {n : ℕ} (φ : Formula n) : Prop :=
  ∀ i : Fin n, φ.leaves.count i = 1

instance {n : ℕ} (φ : Formula n) : Decidable (ReadOnce φ) := by
  unfold ReadOnce; infer_instance

/-- Fuse equal neighbouring entries of a list of operations: `[and, and, or, or, and]` becomes
`[and, or, and]`. -/
def merge : List Op → List Op
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then merge (b :: t) else a :: merge (b :: t)

/-- The levels of the flattened path from `x` to the root, bottom first. -/
def levels {n : ℕ} (φ : Formula n) (x : Fin n) : List Op :=
  merge (φ.path x)

/-- `L(φ, x)`: the number of AND levels of the merged path from `x` to the root strictly above
the bottom level (the bottom level, the first entry of `levels φ x`, is not counted). -/
def andAbove {n : ℕ} (φ : Formula n) (x : Fin n) : ℕ :=
  ((levels φ x).drop 1).count Op.and

/-- `φ` depends on `x`: at some point, setting `x` to `false` and to `true` gives different
values. -/
def Depends {n : ℕ} (φ : Formula n) (x : Fin n) : Prop :=
  ∃ y : Fin n → Bool, φ.eval (Function.update y x false) ≠ φ.eval (Function.update y x true)

instance {n : ℕ} (φ : Formula n) (x : Fin n) : Decidable (Depends φ x) := by
  unfold Depends; infer_instance

/-- The restriction of `φ` at `x := false` is not constant: two points give it different
values. -/
def LowNonconst {n : ℕ} (φ : Formula n) (x : Fin n) : Prop :=
  ∃ y z : Fin n → Bool, φ.eval (Function.update y x false) ≠ φ.eval (Function.update z x false)

instance {n : ℕ} (φ : Formula n) (x : Fin n) : Decidable (LowNonconst φ x) := by
  unfold LowNonconst; infer_instance

/-- The alternating chain on `2m + 1` variables in the layout of the alternating chain rows:
wire `0` is `x`, wire `2j + 1` is `a_(j+1)`, wire `2j + 2` is `b_(j+1)`, and
`F_0 = x`, `F_(j+1) = a_(j+1) OR (b_(j+1) AND F_j)`. -/
def chainAux (m : ℕ) : (j : ℕ) → j ≤ m → Formula (2 * m + 1)
  | 0, _ => Formula.leaf ⟨0, by omega⟩
  | j + 1, h =>
      Formula.node Op.or (Formula.leaf ⟨2 * j + 1, by omega⟩)
        (Formula.node Op.and (Formula.leaf ⟨2 * j + 2, by omega⟩) (chainAux m j (by omega)))

/-- The alternating chain `F_m`. -/
def chain (m : ℕ) : Formula (2 * m + 1) := chainAux m m le_rfl

/-! ## Sanity: the three formulas the second reader worked by hand, and the chain -/

section Sanity

open Formula

/-- `(x or y1) and y2`, with `x, y1, y2` the variables `0, 1, 2`. -/
def hand1 : Formula 3 := node Op.and (node Op.or (leaf 0) (leaf 1)) (leaf 2)
/-- `(x and y1) or y2`. -/
def hand2 : Formula 3 := node Op.or (node Op.and (leaf 0) (leaf 1)) (leaf 2)
/-- `((x and y1) or y2) and y3`. -/
def hand3 : Formula 4 :=
  node Op.and (node Op.or (node Op.and (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)

theorem hand1_L : andAbove hand1 0 = 1 := by decide
theorem hand2_L : andAbove hand2 0 = 0 := by decide
theorem hand3_L : andAbove hand3 0 = 1 := by decide

theorem hand1_scope : ReadOnce hand1 ∧ Depends hand1 0 ∧ LowNonconst hand1 0 := by decide
theorem hand2_scope : ReadOnce hand2 ∧ Depends hand2 0 ∧ LowNonconst hand2 0 := by decide
theorem hand3_scope : ReadOnce hand3 ∧ Depends hand3 0 ∧ LowNonconst hand3 0 := by decide

/-- The red read's prices for the three: `n - 1 + L` is 3, 2, 4. -/
theorem hand_prices :
    3 - 1 + andAbove hand1 0 = 3 ∧ 3 - 1 + andAbove hand2 0 = 2 ∧
      4 - 1 + andAbove hand3 0 = 4 := by decide

theorem chain2_levels : levels (chain 2) 0 = [Op.and, Op.or, Op.and, Op.or] := by decide
theorem chain2_L : andAbove (chain 2) 0 = 1 := by decide
theorem chain2_scope :
    ReadOnce (chain 2) ∧ Depends (chain 2) 0 ∧ LowNonconst (chain 2) 0 := by decide
/-- At `m = 2`, `n - 1 + L = 5 = 3m - 1`, the alternating chain's tapped cost. -/
theorem chain2_price : (2 * 2 + 1) - 1 + andAbove (chain 2) 0 = 3 * 2 - 1 := by decide
theorem chain3_L : andAbove (chain 3) 0 = 2 := by decide

/-- `chain 2` is the chain function of the alternating chain rows (same fold over the list). -/
theorem chain2_eval (y : Fin 5 → Bool) :
    (chain 2).eval y = (List.range 2).foldl
      (fun acc j => (List.ofFn y).getD (2 * j + 1) false ||
        ((List.ofFn y).getD (2 * j + 2) false && acc)) ((List.ofFn y).getD 0 false) := by
  revert y; decide

/-- Merging: equal neighbours fuse, so `and (and x y) z` has a single level above `x`. -/
theorem merge_fuses :
    levels (node Op.and (node Op.and (leaf 0) (leaf 1)) (leaf 2) : Formula 3) 0 = [Op.and] := by
  decide

/-- Out of scope: on an all-AND path the restriction is constant. -/
theorem allAnd_out : ¬ LowNonconst (node Op.and (leaf 0) (leaf 1) : Formula 2) 0 := by decide

end Sanity

end PEqualNP.ReadOnceFormula
