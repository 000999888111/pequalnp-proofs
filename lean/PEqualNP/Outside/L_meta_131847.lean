import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131847_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131847_aux

theorem PEqualNP.Outside.L_meta_131847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15947809178060368554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131847_aux.witness (by decide +kernel)
