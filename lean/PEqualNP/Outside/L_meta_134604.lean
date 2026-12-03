import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [9, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134604_aux

theorem PEqualNP.Outside.L_meta_134604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579316148815130112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134604_aux.witness (by decide +kernel)
