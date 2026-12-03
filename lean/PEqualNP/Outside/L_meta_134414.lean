import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134414

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134414

open PEqualNP.Outside.L_meta_134414 in
theorem PEqualNP.Outside.L_meta_134414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690418486081748992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
