import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132964_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [15, 14]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132964_aux

theorem PEqualNP.Outside.L_meta_132964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433962803600814031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132964_aux.witness (by decide +kernel)
