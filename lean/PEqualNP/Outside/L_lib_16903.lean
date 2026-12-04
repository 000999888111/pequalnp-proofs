import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16903

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [16, 6]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16903

theorem PEqualNP.Outside.L_lib_16903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735866019249049 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16903.C_, PEqualNP.Outside.L_lib_16903.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
