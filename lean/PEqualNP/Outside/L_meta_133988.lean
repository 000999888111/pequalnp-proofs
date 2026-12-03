import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133988_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [7, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133988_aux

theorem PEqualNP.Outside.L_meta_133988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2515861730270706928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133988_aux.witness (by decide +kernel)
