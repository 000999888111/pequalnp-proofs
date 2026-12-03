import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133143_aux

theorem PEqualNP.Outside.L_meta_133143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699969110977399039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133143_aux.witness (by decide +kernel)
