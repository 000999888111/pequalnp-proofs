import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62090

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- An 18-gate circuit from a biclique cover with shared OR trees: wires 0 to 5 are rows,
-- 6 to 11 columns, gate j writes wire 12 + j, the output is the last gate.
def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.and, [14, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [27, 25]⟩, ⟨GateOp.or, [28, 26]⟩], 29⟩

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def shapeB (C : Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : Circuit} (h : shapeB C = true) : Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [okOp]

theorem fits : Monotone2 circ := shapeB_sound (by decide)

theorem back : NestedCover.ReadsBack 12 circ := by
  unfold NestedCover.ReadsBack
  decide

theorem small : circ.size ≤ 21 := by decide

theorem right : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30601569027 (6 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_62090

theorem PEqualNP.Outside.L_meta_62090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30601569027 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62090.circ, PEqualNP.Outside.L_meta_62090.fits,
    PEqualNP.Outside.L_meta_62090.back, PEqualNP.Outside.L_meta_62090.small,
    PEqualNP.Outside.L_meta_62090.right⟩
