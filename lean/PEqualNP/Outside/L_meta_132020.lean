import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132020_aux

theorem PEqualNP.Outside.L_meta_132020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230040056700141548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132020_aux.witness (by decide +kernel)
