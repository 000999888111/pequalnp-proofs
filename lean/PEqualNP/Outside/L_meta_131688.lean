import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131688_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_131688_aux

theorem PEqualNP.Outside.L_meta_131688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11934685814329496883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131688_aux.witness (by decide +kernel)
