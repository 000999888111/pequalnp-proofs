import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132097_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132097_aux

theorem PEqualNP.Outside.L_meta_132097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582041219943126100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132097_aux.witness (by decide +kernel)
