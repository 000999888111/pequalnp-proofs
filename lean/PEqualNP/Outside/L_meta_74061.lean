import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74061

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- An 18-gate circuit found by exact SAT synthesis: wires 0 to 4 are rows,
-- 5 to 9 columns, gate j writes wire 10 + j, the output is the last gate.
def circ : Circuit := ⟨[⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [1, 19]⟩, ⟨GateOp.or, [8, 20]⟩, ⟨GateOp.and, [12, 21]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [13, 23]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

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

theorem back : NestedCover.ReadsBack 10 circ := by
  unfold NestedCover.ReadsBack
  decide

theorem small : circ.size ≤ 18 := by decide

theorem right : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955213 (5 * i.val + j.val)) circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_74061

theorem PEqualNP.Outside.L_meta_74061 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955213 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_74061.circ, PEqualNP.Outside.L_meta_74061.fits,
    PEqualNP.Outside.L_meta_74061.back, PEqualNP.Outside.L_meta_74061.small,
    PEqualNP.Outside.L_meta_74061.right⟩
