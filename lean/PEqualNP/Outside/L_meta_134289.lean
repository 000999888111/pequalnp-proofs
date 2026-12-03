import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134289_aux

theorem PEqualNP.Outside.L_meta_134289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753942462609162255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134289_aux.witness (by decide +kernel)
