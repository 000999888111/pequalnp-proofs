import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135110_aux

theorem PEqualNP.Outside.L_meta_135110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16186148167863304396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135110_aux.witness (by decide +kernel)
