import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134032_aux

theorem PEqualNP.Outside.L_meta_134032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799990086043144176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134032_aux.witness (by decide +kernel)
