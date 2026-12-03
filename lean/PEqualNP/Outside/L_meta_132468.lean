import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132468_aux

theorem PEqualNP.Outside.L_meta_132468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14680345000472282453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132468_aux.witness (by decide +kernel)
