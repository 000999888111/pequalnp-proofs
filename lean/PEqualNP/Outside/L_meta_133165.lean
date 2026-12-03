import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133165_aux

theorem PEqualNP.Outside.L_meta_133165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12443424535234989066 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133165_aux.witness (by decide +kernel)
