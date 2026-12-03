import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133064_aux

theorem PEqualNP.Outside.L_meta_133064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248904764249276992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133064_aux.witness (by decide +kernel)
