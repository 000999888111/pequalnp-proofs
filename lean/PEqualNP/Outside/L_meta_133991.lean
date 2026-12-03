import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133991_aux

theorem PEqualNP.Outside.L_meta_133991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1067369402477838336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133991_aux.witness (by decide +kernel)
