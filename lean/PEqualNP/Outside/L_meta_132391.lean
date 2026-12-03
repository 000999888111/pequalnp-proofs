import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132391_aux

theorem PEqualNP.Outside.L_meta_132391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313109537514062595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132391_aux.witness (by decide +kernel)
