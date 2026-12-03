import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134105_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134105_aux

theorem PEqualNP.Outside.L_meta_134105 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6659799569248878572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134105_aux.witness (by decide +kernel)
