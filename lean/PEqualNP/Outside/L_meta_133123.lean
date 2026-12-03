import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133123_aux

theorem PEqualNP.Outside.L_meta_133123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14986302783101219378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133123_aux.witness (by decide +kernel)
