import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135170_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135170_aux

theorem PEqualNP.Outside.L_meta_135170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970179338512671402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135170_aux.witness (by decide +kernel)
