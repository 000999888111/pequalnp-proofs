import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132497_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132497_aux

theorem PEqualNP.Outside.L_meta_132497 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3722788110436663296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132497_aux.witness (by decide +kernel)
