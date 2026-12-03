import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133074_aux

theorem PEqualNP.Outside.L_meta_133074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12296288461308375863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133074_aux.witness (by decide +kernel)
