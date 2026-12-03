import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135340_aux

theorem PEqualNP.Outside.L_meta_135340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (175492750907156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135340_aux.witness (by decide +kernel)
