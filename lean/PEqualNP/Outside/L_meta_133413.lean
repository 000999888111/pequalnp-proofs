import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133413_aux

theorem PEqualNP.Outside.L_meta_133413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70988864653115306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133413_aux.witness (by decide +kernel)
