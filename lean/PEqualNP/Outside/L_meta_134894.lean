import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134894_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134894_aux

theorem PEqualNP.Outside.L_meta_134894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373785760520457471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134894_aux.witness (by decide +kernel)
