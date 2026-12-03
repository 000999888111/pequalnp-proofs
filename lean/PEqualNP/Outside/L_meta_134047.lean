import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134047_aux

theorem PEqualNP.Outside.L_meta_134047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6768027247642956000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134047_aux.witness (by decide +kernel)
