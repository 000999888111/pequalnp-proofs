import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132176_aux

theorem PEqualNP.Outside.L_meta_132176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126510436729195155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132176_aux.witness (by decide +kernel)
