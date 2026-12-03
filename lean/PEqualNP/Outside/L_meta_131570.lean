import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131570_aux

theorem PEqualNP.Outside.L_meta_131570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408257053304243266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131570_aux.witness (by decide +kernel)
