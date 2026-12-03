import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133040_aux

theorem PEqualNP.Outside.L_meta_133040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391414743955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133040_aux.witness (by decide +kernel)
