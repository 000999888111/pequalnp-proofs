import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131491_aux

theorem PEqualNP.Outside.L_meta_131491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17420189181174392079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131491_aux.witness (by decide +kernel)
