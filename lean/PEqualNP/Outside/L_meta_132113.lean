import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132113_aux

theorem PEqualNP.Outside.L_meta_132113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (944917359703821564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132113_aux.witness (by decide +kernel)
