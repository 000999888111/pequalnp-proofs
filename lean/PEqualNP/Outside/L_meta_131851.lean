import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131851_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131851_aux

theorem PEqualNP.Outside.L_meta_131851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985752059623261263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131851_aux.witness (by decide +kernel)
