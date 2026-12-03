import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134587_aux

theorem PEqualNP.Outside.L_meta_134587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889336271422051598 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134587_aux.witness (by decide +kernel)
