import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135283_aux

theorem PEqualNP.Outside.L_meta_135283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14901472769764993536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135283_aux.witness (by decide +kernel)
