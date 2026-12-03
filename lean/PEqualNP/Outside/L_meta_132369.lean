import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132369
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132369

theorem PEqualNP.Outside.L_meta_132369 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139472725158439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132369.witness (by decide +kernel)
