import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134624_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134624_aux

theorem PEqualNP.Outside.L_meta_134624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542123381131127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134624_aux.witness (by decide +kernel)
