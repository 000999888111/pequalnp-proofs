import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133115_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133115_aux

theorem PEqualNP.Outside.L_meta_133115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (737458846936727586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133115_aux.witness (by decide +kernel)
