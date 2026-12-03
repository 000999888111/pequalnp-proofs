import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132366_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [16, 17]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_132366_aux

theorem PEqualNP.Outside.L_meta_132366 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6908469946733330560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132366_aux.witness (by decide +kernel)
