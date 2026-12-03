import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134051_aux

theorem PEqualNP.Outside.L_meta_134051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17329992657612381469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134051_aux.witness (by decide +kernel)
