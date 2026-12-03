import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134611_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134611_aux

theorem PEqualNP.Outside.L_meta_134611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51508815836151550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134611_aux.witness (by decide +kernel)
