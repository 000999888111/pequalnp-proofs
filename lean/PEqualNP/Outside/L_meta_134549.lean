import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134549_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134549_aux

theorem PEqualNP.Outside.L_meta_134549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15412655903094341666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134549_aux.witness (by decide +kernel)
