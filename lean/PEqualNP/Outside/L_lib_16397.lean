import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16397

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [12, 9]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16397

theorem PEqualNP.Outside.L_lib_16397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9273339016364885046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16397.C_, PEqualNP.Outside.L_lib_16397.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
