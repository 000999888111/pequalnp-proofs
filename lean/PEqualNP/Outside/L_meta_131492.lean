import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131492_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131492_aux

theorem PEqualNP.Outside.L_meta_131492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5116971135068209152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131492_aux.witness (by decide +kernel)
