import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133147_aux

theorem PEqualNP.Outside.L_meta_133147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3974142619837442216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133147_aux.witness (by decide +kernel)
