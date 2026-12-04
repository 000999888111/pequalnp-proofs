import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16424

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_lib_16424

theorem PEqualNP.Outside.L_lib_16424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757416372875289122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16424.C_, PEqualNP.Outside.L_lib_16424.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
