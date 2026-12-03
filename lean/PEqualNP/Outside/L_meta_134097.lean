import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134097_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134097_aux

theorem PEqualNP.Outside.L_meta_134097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225260354339140288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134097_aux.witness (by decide +kernel)
