import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133431_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133431_aux

theorem PEqualNP.Outside.L_meta_133431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144159292287136017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133431_aux.witness (by decide +kernel)
