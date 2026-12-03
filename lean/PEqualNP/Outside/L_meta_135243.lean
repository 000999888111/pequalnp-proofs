import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135243_aux

theorem PEqualNP.Outside.L_meta_135243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4528420590609533064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135243_aux.witness (by decide +kernel)
