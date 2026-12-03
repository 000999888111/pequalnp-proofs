import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135494

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135494

open PEqualNP.Outside.L_meta_135494 in
theorem PEqualNP.Outside.L_meta_135494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086362237262299393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
