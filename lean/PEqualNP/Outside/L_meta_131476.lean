import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131476_aux

theorem PEqualNP.Outside.L_meta_131476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (752675572642148464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131476_aux.witness (by decide +kernel)
