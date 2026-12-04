import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16689

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16689

theorem PEqualNP.Outside.L_lib_16689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361634033743757098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16689.C_, PEqualNP.Outside.L_lib_16689.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
