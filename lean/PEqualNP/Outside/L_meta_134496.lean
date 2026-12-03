import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134496

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134496

open PEqualNP.Outside.L_meta_134496 in
theorem PEqualNP.Outside.L_meta_134496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5906561005410321152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
