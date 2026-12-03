import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131439_aux

theorem PEqualNP.Outside.L_meta_131439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961769831528575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131439_aux.witness (by decide +kernel)
