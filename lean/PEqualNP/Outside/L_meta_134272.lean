import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134272

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134272

open PEqualNP.Outside.L_meta_134272 in
theorem PEqualNP.Outside.L_meta_134272 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12591787501137691652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
