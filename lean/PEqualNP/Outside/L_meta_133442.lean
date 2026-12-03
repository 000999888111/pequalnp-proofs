import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133442_aux

theorem PEqualNP.Outside.L_meta_133442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1322749327408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133442_aux.witness (by decide +kernel)
