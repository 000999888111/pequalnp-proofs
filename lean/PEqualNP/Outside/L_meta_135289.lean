import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135289_aux

theorem PEqualNP.Outside.L_meta_135289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578660968922281814 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135289_aux.witness (by decide +kernel)
