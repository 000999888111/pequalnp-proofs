import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131610_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131610_aux

theorem PEqualNP.Outside.L_meta_131610 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18031016785825495786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131610_aux.witness (by decide +kernel)
