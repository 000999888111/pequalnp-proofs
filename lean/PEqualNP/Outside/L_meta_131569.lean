import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131569_aux

theorem PEqualNP.Outside.L_meta_131569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2296025543407050240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131569_aux.witness (by decide +kernel)
