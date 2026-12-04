import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16728

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.and, [3, 0]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_lib_16728

theorem PEqualNP.Outside.L_lib_16728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3980961340217631402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_lib_16728.C_, PEqualNP.Outside.L_lib_16728.fanInTwoB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
