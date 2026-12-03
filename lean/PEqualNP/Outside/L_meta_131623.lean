import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131623_aux

theorem PEqualNP.Outside.L_meta_131623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872320040531288746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131623_aux.witness (by decide +kernel)
