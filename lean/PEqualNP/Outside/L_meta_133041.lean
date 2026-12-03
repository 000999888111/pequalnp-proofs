import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133041_aux

theorem PEqualNP.Outside.L_meta_133041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084429111550038096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133041_aux.witness (by decide +kernel)
