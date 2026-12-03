import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131470_aux

theorem PEqualNP.Outside.L_meta_131470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442429543693169493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131470_aux.witness (by decide +kernel)
