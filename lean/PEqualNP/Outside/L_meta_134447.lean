import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134447

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134447

open PEqualNP.Outside.L_meta_134447 in
theorem PEqualNP.Outside.L_meta_134447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18303748257126412533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
