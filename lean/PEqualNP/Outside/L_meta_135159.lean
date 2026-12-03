import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135159_aux

theorem PEqualNP.Outside.L_meta_135159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7128847244201083008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135159_aux.witness (by decide +kernel)
