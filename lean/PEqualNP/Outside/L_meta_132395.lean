import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [15, 13]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_132395_aux

theorem PEqualNP.Outside.L_meta_132395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12749709604003263487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132395_aux.witness (by decide +kernel)
