import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 10]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135058_aux

theorem PEqualNP.Outside.L_meta_135058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8640981525006959808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135058_aux.witness (by decide +kernel)
