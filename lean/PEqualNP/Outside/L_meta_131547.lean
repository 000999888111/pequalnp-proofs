import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131547_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [6, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131547_aux

theorem PEqualNP.Outside.L_meta_131547 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766966791492075520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131547_aux.witness (by decide +kernel)
