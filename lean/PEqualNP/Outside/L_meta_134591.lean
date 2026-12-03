import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134591_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134591_aux

theorem PEqualNP.Outside.L_meta_134591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12656527847751759671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134591_aux.witness (by decide +kernel)
