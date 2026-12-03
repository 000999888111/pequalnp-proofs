import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133007_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [14, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133007_aux

theorem PEqualNP.Outside.L_meta_133007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420064760262054128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133007_aux.witness (by decide +kernel)
