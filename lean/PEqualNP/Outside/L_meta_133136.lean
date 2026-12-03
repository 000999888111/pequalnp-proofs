import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133136_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133136_aux

theorem PEqualNP.Outside.L_meta_133136 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13839432323781396572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133136_aux.witness (by decide +kernel)
