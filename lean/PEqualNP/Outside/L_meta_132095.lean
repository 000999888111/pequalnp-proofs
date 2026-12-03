import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132095_aux

theorem PEqualNP.Outside.L_meta_132095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12306273761212499200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132095_aux.witness (by decide +kernel)
