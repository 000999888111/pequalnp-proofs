import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131443_aux

theorem PEqualNP.Outside.L_meta_131443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14702775086968729656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131443_aux.witness (by decide +kernel)
