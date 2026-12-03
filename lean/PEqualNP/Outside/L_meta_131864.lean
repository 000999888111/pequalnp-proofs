import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131864_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_131864_aux

theorem PEqualNP.Outside.L_meta_131864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379752969121754848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131864_aux.witness (by decide +kernel)
