import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131489_aux

theorem PEqualNP.Outside.L_meta_131489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23080992639180554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131489_aux.witness (by decide +kernel)
