import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131504_aux

theorem PEqualNP.Outside.L_meta_131504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2147161269324021504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131504_aux.witness (by decide +kernel)
