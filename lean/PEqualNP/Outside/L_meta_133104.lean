import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133104_aux

theorem PEqualNP.Outside.L_meta_133104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9624057716969243904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133104_aux.witness (by decide +kernel)
