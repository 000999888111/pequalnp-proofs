import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135224_aux

theorem PEqualNP.Outside.L_meta_135224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1150681494470568584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135224_aux.witness (by decide +kernel)
