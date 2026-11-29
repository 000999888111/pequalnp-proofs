import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69715

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
    { op := .not, inputs := [0] },
    { op := .not, inputs := [1] },
    { op := .not, inputs := [2] },
    { op := .not, inputs := [3] },
    { op := .and, inputs := [11, 8] },
    { op := .and, inputs := [11, 0] },
    { op := .and, inputs := [3, 8] },
    { op := .and, inputs := [3, 0] },
    { op := .and, inputs := [10, 9] },
    { op := .and, inputs := [10, 1] },
    { op := .and, inputs := [2, 9] },
    { op := .and, inputs := [2, 1] },
    { op := .or, inputs := [17, 18] },
    { op := .and, inputs := [12, 19] },
    { op := .and, inputs := [15, 16] },
    { op := .or, inputs := [21, 22] },
    { op := .and, inputs := [11, 16] },
    { op := .and, inputs := [3, 19] },
    { op := .or, inputs := [24, 25] },
    { op := .and, inputs := [8, 16] },
    { op := .and, inputs := [0, 19] },
    { op := .or, inputs := [27, 28] },
    { op := .and, inputs := [26, 29] },
    { op := .and, inputs := [14, 20] },
    { op := .or, inputs := [30, 31] },
    { op := .and, inputs := [13, 20] },
    { op := .or, inputs := [14, 33] },
    { op := .not, inputs := [4] },
    { op := .not, inputs := [5] },
    { op := .not, inputs := [6] },
    { op := .not, inputs := [7] },
    { op := .and, inputs := [38, 35] },
    { op := .and, inputs := [38, 4] },
    { op := .and, inputs := [7, 35] },
    { op := .and, inputs := [7, 4] },
    { op := .and, inputs := [37, 36] },
    { op := .and, inputs := [37, 5] },
    { op := .and, inputs := [6, 36] },
    { op := .and, inputs := [6, 5] },
    { op := .or, inputs := [44, 45] },
    { op := .and, inputs := [39, 46] },
    { op := .and, inputs := [42, 43] },
    { op := .or, inputs := [48, 49] },
    { op := .and, inputs := [38, 43] },
    { op := .and, inputs := [7, 46] },
    { op := .or, inputs := [51, 52] },
    { op := .and, inputs := [35, 43] },
    { op := .and, inputs := [4, 46] },
    { op := .or, inputs := [54, 55] },
    { op := .and, inputs := [53, 56] },
    { op := .and, inputs := [41, 47] },
    { op := .or, inputs := [57, 58] },
    { op := .and, inputs := [40, 47] },
    { op := .or, inputs := [41, 60] },
    { op := .and, inputs := [17, 44] },
    { op := .and, inputs := [18, 45] },
    { op := .or, inputs := [62, 63] },
    { op := .and, inputs := [11, 38] },
    { op := .and, inputs := [0, 4] },
    { op := .or, inputs := [65, 66] },
    { op := .and, inputs := [64, 67] },
    { op := .or, inputs := [32, 59] },
    { op := .or, inputs := [69, 68] },
    { op := .and, inputs := [26, 53] },
    { op := .or, inputs := [70, 71] },
    { op := .and, inputs := [34, 61] },
    { op := .or, inputs := [72, 73] },
    { op := .and, inputs := [29, 56] },
    { op := .or, inputs := [74, 75] },
    { op := .or, inputs := [23, 50] },
    { op := .not, inputs := [77] },
    { op := .and, inputs := [78, 76] }
  ], output := 79 }

def gateOk (g : PEqualNP.CircuitLowerBounds.Gate) : Bool :=
  match g.op with
  | .and => g.inputs.length ≤ 2
  | .or => g.inputs.length ≤ 2
  | .not => g.inputs.length ≤ 2
  | _ => false

theorem fanInTwo_circuit : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro g hg
  have h : circuit.gates.all gateOk = true := by decide
  have hok := List.all_eq_true.mp h g hg
  cases hop : g.op <;> simp [gateOk, hop] at hok ⊢
  all_goals exact hok

theorem size_circuit : circuit.size ≤ 89 := by
  decide

def toNat8 (x : Fin 8 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
  (if x 4 then 16 else 0) + (if x 5 then 32 else 0) + (if x 6 then 64 else 0) + (if x 7 then 128 else 0)

theorem toNat8_eq_sum (x : Fin 8 → Bool) :
    (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0) = toNat8 x := by
  rw [Fin.sum_univ_eight]
  simp [toNat8, add_assoc]

theorem toNat8_lt (x : Fin 8 → Bool) : toNat8 x < 256 := by
  have hb : ∀ (b : Bool) (w : ℕ), (if b then w else 0) ≤ w := fun b w => by cases b <;> simp
  unfold toNat8
  linarith [hb (x 0) 1, hb (x 1) 2, hb (x 2) 4, hb (x 3) 8,
            hb (x 4) 16, hb (x 5) 32, hb (x 6) 64, hb (x 7) 128]

def toFin256 (x : Fin 8 → Bool) : Fin 256 :=
  ⟨toNat8 x, toNat8_lt x⟩

theorem toFin256_val (x : Fin 8 → Bool) : (toFin256 x).val = toNat8 x :=
  rfl

def bitsOf (k : Fin 256) : List Bool :=
  [k.val.testBit 0, k.val.testBit 1, k.val.testBit 2, k.val.testBit 3,
   k.val.testBit 4, k.val.testBit 5, k.val.testBit 6, k.val.testBit 7]

theorem testBit_toNat8 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    let n := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
             (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)
    [n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3,
     n.testBit 4, n.testBit 5, n.testBit 6, n.testBit 7] =
    [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide

theorem bitsOf_toFin256 (x : Fin 8 → Bool) :
    bitsOf (toFin256 x) = List.ofFn x := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact testBit_toNat8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

end PEqualNP.Outside.L_meta_69715

theorem PEqualNP.Outside.L_meta_69715 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0)) 89) := by
  refine ⟨PEqualNP.Outside.L_meta_69715.circuit, PEqualNP.Outside.L_meta_69715.fanInTwo_circuit, PEqualNP.Outside.L_meta_69715.size_circuit, fun x => ?_⟩
  dsimp only
  rw [PEqualNP.Outside.L_meta_69715.toNat8_eq_sum x, ← PEqualNP.Outside.L_meta_69715.toFin256_val x, ← PEqualNP.Outside.L_meta_69715.bitsOf_toFin256 x]
  generalize PEqualNP.Outside.L_meta_69715.toFin256 x = k
  revert k
  decide +kernel
