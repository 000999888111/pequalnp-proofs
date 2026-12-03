import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134560_aux

theorem PEqualNP.Outside.L_meta_134560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126489595385741392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134560_aux.witness (by decide +kernel)
