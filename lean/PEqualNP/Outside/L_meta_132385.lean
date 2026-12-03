import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132385
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132385

theorem PEqualNP.Outside.L_meta_132385 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062522518532849797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132385.witness (by decide +kernel)
