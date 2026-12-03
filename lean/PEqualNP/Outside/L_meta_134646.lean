import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134646_aux

theorem PEqualNP.Outside.L_meta_134646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (235932612437671930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134646_aux.witness (by decide +kernel)
