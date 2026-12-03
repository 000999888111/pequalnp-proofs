import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134561_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134561_aux

theorem PEqualNP.Outside.L_meta_134561 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293594671565129218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134561_aux.witness (by decide +kernel)
