import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132388_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [14, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132388_aux

theorem PEqualNP.Outside.L_meta_132388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557313645960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132388_aux.witness (by decide +kernel)
