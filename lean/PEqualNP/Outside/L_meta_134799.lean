import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134799

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [10, 15]⟩,
    ⟨GateOp.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134799

open PEqualNP.Outside.L_meta_134799 in
theorem PEqualNP.Outside.L_meta_134799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014671415998951477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
