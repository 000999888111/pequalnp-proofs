import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16426

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 6]⟩], 16⟩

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

end PEqualNP.Outside.L_lib_16426

theorem PEqualNP.Outside.L_lib_16426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152651755108108960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_lib_16426.C_, PEqualNP.Outside.L_lib_16426.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
