import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134546_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134546_aux

theorem PEqualNP.Outside.L_meta_134546 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576734462972460002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134546_aux.witness (by decide +kernel)
