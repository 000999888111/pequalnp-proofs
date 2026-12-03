import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133067_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133067_aux

theorem PEqualNP.Outside.L_meta_133067 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (537937315678658592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133067_aux.witness (by decide +kernel)
