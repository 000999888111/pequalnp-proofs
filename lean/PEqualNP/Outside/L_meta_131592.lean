import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131592_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131592_aux

theorem PEqualNP.Outside.L_meta_131592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14473936979241582527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131592_aux.witness (by decide +kernel)
