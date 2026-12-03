import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134544_aux

theorem PEqualNP.Outside.L_meta_134544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18277862401932526591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134544_aux.witness (by decide +kernel)
