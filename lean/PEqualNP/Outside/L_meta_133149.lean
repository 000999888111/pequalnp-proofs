import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133149_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133149_aux

theorem PEqualNP.Outside.L_meta_133149 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14395482463914297090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133149_aux.witness (by decide +kernel)
