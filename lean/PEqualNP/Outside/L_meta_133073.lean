import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133073_aux

theorem PEqualNP.Outside.L_meta_133073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11869215925682503731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133073_aux.witness (by decide +kernel)
