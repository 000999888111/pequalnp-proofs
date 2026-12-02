import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131107_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131107_aux

theorem PEqualNP.Outside.L_meta_131107 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12609989870509618416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131107_aux.witness (by decide +kernel)
