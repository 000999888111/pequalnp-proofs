import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135106_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [6, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135106_aux

theorem PEqualNP.Outside.L_meta_135106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081982336735392546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135106_aux.witness (by decide +kernel)
