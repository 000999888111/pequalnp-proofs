import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131051_aux

theorem PEqualNP.Outside.L_meta_131051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12667710737716907268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131051_aux.witness (by decide +kernel)
