import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135067_aux

theorem PEqualNP.Outside.L_meta_135067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12010597723690241036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135067_aux.witness (by decide +kernel)
