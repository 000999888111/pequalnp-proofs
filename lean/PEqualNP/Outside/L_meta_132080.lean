import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132080_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [17, 13]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132080_aux

theorem PEqualNP.Outside.L_meta_132080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800097724217016533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132080_aux.witness (by decide +kernel)
