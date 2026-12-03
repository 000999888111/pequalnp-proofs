import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134075_aux

theorem PEqualNP.Outside.L_meta_134075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373218391197548288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134075_aux.witness (by decide +kernel)
