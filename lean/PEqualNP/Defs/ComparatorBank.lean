import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi

/-!
  Comparator networks and their bank (notes/meta3-legs/AA-netdefs/NOTES.md).

  A comparator network on `n` wires is a list of pairs `(a, b)` of lanes. Comparator `(a, b)`
  puts the AND of the two lane values on lane `a` and the OR on lane `b` (when `a = b` it leaves
  the lane as it is). `Sorts N`: for every input the final lanes are non-decreasing in the lane
  index (`false ≤ true`).

  `bank N` is every wire value at every moment plus the raw inputs: the `n` raw inputs in lane
  order, then for every comparator in order its AND output and its OR output, each as a Boolean
  function of the input `x : Fin n → Bool`.

  `del i k x`: at least `k` of the inputs other than `i` are true.

  A further-gate circuit over a base `B` (a list of Boolean functions) is a list of gates. Wire
  `w < B.length` is base function `w`; wire `B.length + g` is gate `g`. A gate has an op (and, or,
  not) and two wire indices; a NOT reads only its first index. `WellFormed B gates`: both indices
  of gate `g` are wires before it (`< B.length + g`), so no read is out of range and no free
  constant enters. (The evaluator reads an out-of-range wire as `false`, but every statement here
  assumes `WellFormed`, under which no such read occurs.) `Positive`: no NOT. `Computes B gates f`:
  some wire in range (base or gate) equals `f` on every input. `ComputesAll`: every `f` in a list
  is computed.
-/

namespace PEqualNP.ComparatorBank

/-- a comparator network on `n` wires -/
abbrev Network (n : Nat) := List (Fin n × Fin n)

/-- one comparator `(a, b)` on lane values `v`: AND on lane `a`, OR on lane `b` -/
def applyComp {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) : Fin n → Bool :=
  fun l => if l = c.1 then (v c.1 && v c.2) else if l = c.2 then (v c.1 || v c.2) else v l

/-- the lane values after running the whole network on input `x` -/
def run {n : Nat} (N : Network n) (x : Fin n → Bool) : Fin n → Bool :=
  N.foldl applyComp x

/-- the two outputs of comparator `c` when it is number `t` of `N` (it sees the lanes after the
first `t` comparators) -/
def compOut {n : Nat} (N : Network n) (t : Nat) (c : Fin n × Fin n) :
    List ((Fin n → Bool) → Bool) :=
  [fun x => run (N.take t) x c.1 && run (N.take t) x c.2,
   fun x => run (N.take t) x c.1 || run (N.take t) x c.2]

/-- the raw inputs, then for every comparator in order its AND output and its OR output -/
def bank {n : Nat} (N : Network n) : List ((Fin n → Bool) → Bool) :=
  (List.finRange n).map (fun i x => x i) ++
    (List.finRange N.length).flatMap (fun t => compOut N t.val N[t])

/-- the final lanes are non-decreasing in the lane index, for every input -/
def Sorts {n : Nat} (N : Network n) : Prop :=
  ∀ x : Fin n → Bool, ∀ a b : Fin n, a ≤ b → run N x a ≤ run N x b

/-- at least `k` of the inputs other than `i` are true -/
def del {n : Nat} (i : Fin n) (k : Nat) (x : Fin n → Bool) : Bool :=
  decide (k ≤ (List.finRange n).countP (fun j => decide (j ≠ i) && x j))

inductive Op where
  | and
  | or
  | not
  deriving DecidableEq, Repr

/-- a gate: an op and two wire indices (a NOT reads only `a`) -/
structure Gate where
  op : Op
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- the value of one gate, given the values of all earlier wires -/
def gateVal (vals : List Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => vals.getD g.a false && vals.getD g.b false
  | .or => vals.getD g.a false || vals.getD g.b false
  | .not => !(vals.getD g.a false)

/-- the values of all wires, base first, then the gates in order -/
def wireVals {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (x : Fin n → Bool) : List Bool :=
  gates.foldl (fun vals g => vals ++ [gateVal vals g]) (B.map (fun f => f x))

/-- the value of wire `w` on input `x` (`false` out of range; never read under `WellFormed`) -/
def evalWire {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (x : Fin n → Bool) (w : Nat) : Bool :=
  (wireVals B gates x).getD w false

/-- both indices of gate `g` name wires before it -/
def WellFormed {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate) : Prop :=
  ∀ g : Fin gates.length, gates[g].a < B.length + g.val ∧ gates[g].b < B.length + g.val

/-- no NOT gate -/
def Positive (gates : List Gate) : Prop :=
  ∀ g ∈ gates, g.op ≠ Op.not

/-- the number of NOT gates -/
def notCount (gates : List Gate) : Nat :=
  gates.countP (fun g => decide (g.op = Op.not))

/-- some wire in range, base or gate, equals `f` on every input -/
def Computes {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ w, w < B.length + gates.length ∧ ∀ x, evalWire B gates x w = f x

/-- every function of the list is computed (one circuit for all) -/
def ComputesAll {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (fs : List ((Fin n → Bool) → Bool)) : Prop :=
  ∀ f ∈ fs, Computes B gates f

/-! ## Sanity -/

/-- the one-comparator network on two wires -/
def net2 : Network 2 := [((0 : Fin 2), (1 : Fin 2))]

theorem bank_net2_length : (bank net2).length = 4 := by decide

theorem sorts_net2 : Sorts net2 := by
  unfold Sorts
  decide

/-- the three-wire sorter (0,1),(1,2),(0,1) -/
def net3 : Network 3 := [((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 1)]

theorem bank_net3_length : (bank net3).length = 9 := by decide

theorem sorts_net3 : Sorts net3 := by
  unfold Sorts
  decide

/-- a two-comparator network on three wires that does not sort -/
theorem not_sorts_short : ¬ Sorts ([((0 : Fin 3), (1 : Fin 3)), (1, 2)] : Network 3) := by
  unfold Sorts
  decide

theorem del3_a : del (0 : Fin 3) 1 (fun j => decide (j = 0)) = false := by decide
theorem del3_b : del (0 : Fin 3) 1 (fun j => decide (j = 2)) = true := by decide
theorem del3_c : del (1 : Fin 3) 2 (fun _ => true) = true := by decide
theorem del3_d : del (1 : Fin 3) 2 (fun j => decide (j ≠ 2)) = false := by decide
theorem del3_e : del (2 : Fin 3) 0 (fun _ => false) = true := by decide

/-- a positive one-gate circuit computes the AND of two base functions -/
theorem and_one_gate {n : Nat} (f g : (Fin n → Bool) → Bool) :
    WellFormed [f, g] [⟨Op.and, 0, 1⟩] ∧ Positive [⟨Op.and, 0, 1⟩] ∧
      Computes [f, g] [⟨Op.and, 0, 1⟩] (fun x => f x && g x) := by
  refine ⟨?_, ?_, ⟨2, by simp, fun x => rfl⟩⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact ⟨by simp, by simp⟩
  · intro h hm
    simp at hm
    subst hm
    decide

/-- the same over the bank of the two-wire network: x0 AND x1 is already base wire 2 -/
theorem bank_net2_and : Computes (bank net2) [] (fun x => x 0 && x 1) :=
  ⟨2, by decide, fun x => rfl⟩

end PEqualNP.ComparatorBank
