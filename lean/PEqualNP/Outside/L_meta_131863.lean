import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131863_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131863_aux

theorem PEqualNP.Outside.L_meta_131863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437170617368244400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131863_aux.witness (by decide +kernel)
