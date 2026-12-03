import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134623_aux

theorem PEqualNP.Outside.L_meta_134623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3731453056622053376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134623_aux.witness (by decide +kernel)
