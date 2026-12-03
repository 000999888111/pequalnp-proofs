import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132469_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132469_aux

theorem PEqualNP.Outside.L_meta_132469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19196880521805438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132469_aux.witness (by decide +kernel)
