import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133151_aux

theorem PEqualNP.Outside.L_meta_133151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9172886311734911872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133151_aux.witness (by decide +kernel)
