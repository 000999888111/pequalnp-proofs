import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16432

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16432

theorem PEqualNP.Outside.L_lib_16432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152427970182971306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16432.C_, PEqualNP.Outside.L_lib_16432.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
