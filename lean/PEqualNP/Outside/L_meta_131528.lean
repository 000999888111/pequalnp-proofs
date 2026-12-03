import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131528_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131528_aux

theorem PEqualNP.Outside.L_meta_131528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3766204384539639466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131528_aux.witness (by decide +kernel)
