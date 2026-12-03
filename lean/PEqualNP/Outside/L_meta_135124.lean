import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135124_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135124_aux

theorem PEqualNP.Outside.L_meta_135124 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216791810562521800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135124_aux.witness (by decide +kernel)
