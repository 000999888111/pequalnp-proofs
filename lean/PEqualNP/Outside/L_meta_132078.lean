import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [13, 4]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132078_aux

theorem PEqualNP.Outside.L_meta_132078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374122417324946933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132078_aux.witness (by decide +kernel)
