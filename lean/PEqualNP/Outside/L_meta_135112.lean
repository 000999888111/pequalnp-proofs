import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135112

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135112

open PEqualNP.Outside.L_meta_135112 in
theorem PEqualNP.Outside.L_meta_135112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169391858947697327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
