import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131799_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131799_aux

theorem PEqualNP.Outside.L_meta_131799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682013403778155490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131799_aux.witness (by decide +kernel)
