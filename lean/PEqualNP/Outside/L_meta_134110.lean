import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134110_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134110_aux

theorem PEqualNP.Outside.L_meta_134110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612725460198420640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134110_aux.witness (by decide +kernel)
