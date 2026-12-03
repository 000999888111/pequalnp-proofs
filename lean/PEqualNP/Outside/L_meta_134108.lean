import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134108_aux

theorem PEqualNP.Outside.L_meta_134108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (936411038993015008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134108_aux.witness (by decide +kernel)
