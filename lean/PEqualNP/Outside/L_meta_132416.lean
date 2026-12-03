import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132416_aux

theorem PEqualNP.Outside.L_meta_132416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306847697439537661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132416_aux.witness (by decide +kernel)
