import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131702_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131702_aux

theorem PEqualNP.Outside.L_meta_131702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294742894429820279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131702_aux.witness (by decide +kernel)
