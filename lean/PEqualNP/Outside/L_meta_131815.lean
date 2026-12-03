import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131815_aux

theorem PEqualNP.Outside.L_meta_131815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (791220636405529576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131815_aux.witness (by decide +kernel)
