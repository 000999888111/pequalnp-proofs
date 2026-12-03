import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132453_aux

theorem PEqualNP.Outside.L_meta_132453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835181203814576247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132453_aux.witness (by decide +kernel)
