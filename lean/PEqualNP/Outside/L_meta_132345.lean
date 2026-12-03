import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132345_aux

theorem PEqualNP.Outside.L_meta_132345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302666415073665778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132345_aux.witness (by decide +kernel)
