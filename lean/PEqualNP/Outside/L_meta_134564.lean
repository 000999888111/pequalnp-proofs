import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134564_aux

theorem PEqualNP.Outside.L_meta_134564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251331408846804476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134564_aux.witness (by decide +kernel)
