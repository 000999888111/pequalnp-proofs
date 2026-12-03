import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134541

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.and, [6, 14]⟩,
    ⟨GateOp.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134541

open PEqualNP.Outside.L_meta_134541 in
theorem PEqualNP.Outside.L_meta_134541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217242550308687043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay witness (by decide +kernel)
