import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [13, 6]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135638_aux

theorem PEqualNP.Outside.L_meta_135638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375493133673352396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135638_aux.witness (by decide +kernel)
