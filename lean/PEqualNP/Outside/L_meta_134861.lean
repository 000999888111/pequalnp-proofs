import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134861_aux

theorem PEqualNP.Outside.L_meta_134861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649822997977637546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134861_aux.witness (by decide +kernel)
