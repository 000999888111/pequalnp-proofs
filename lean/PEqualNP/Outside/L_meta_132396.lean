import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 12]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132396_aux

theorem PEqualNP.Outside.L_meta_132396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5905082448305848320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132396_aux.witness (by decide +kernel)
