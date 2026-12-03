import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132432_aux

theorem PEqualNP.Outside.L_meta_132432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254005306753020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132432_aux.witness (by decide +kernel)
