import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135531

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [1, 11]⟩,
    ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135531

open PEqualNP.Outside.L_meta_135531 in
theorem PEqualNP.Outside.L_meta_135531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16602223308342554624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
