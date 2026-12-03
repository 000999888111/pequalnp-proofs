import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135171_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135171_aux

theorem PEqualNP.Outside.L_meta_135171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085132261949242056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135171_aux.witness (by decide +kernel)
