import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131607_aux

theorem PEqualNP.Outside.L_meta_131607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1292236087995797504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131607_aux.witness (by decide +kernel)
