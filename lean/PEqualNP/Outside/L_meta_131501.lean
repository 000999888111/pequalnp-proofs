import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131501_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131501_aux

theorem PEqualNP.Outside.L_meta_131501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13479467958963060928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131501_aux.witness (by decide +kernel)
