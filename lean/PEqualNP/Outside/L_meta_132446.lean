import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132446_aux

theorem PEqualNP.Outside.L_meta_132446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672809123307061248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132446_aux.witness (by decide +kernel)
