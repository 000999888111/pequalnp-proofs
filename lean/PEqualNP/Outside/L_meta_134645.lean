import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134645_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134645_aux

theorem PEqualNP.Outside.L_meta_134645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13542042235980020908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134645_aux.witness (by decide +kernel)
