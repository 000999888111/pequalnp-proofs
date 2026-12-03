import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132533_aux

theorem PEqualNP.Outside.L_meta_132533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3395760436765796992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132533_aux.witness (by decide +kernel)
