import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133005_aux

theorem PEqualNP.Outside.L_meta_133005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (909824916514187424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133005_aux.witness (by decide +kernel)
