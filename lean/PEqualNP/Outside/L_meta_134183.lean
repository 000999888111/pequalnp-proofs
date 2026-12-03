import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134183_aux

theorem PEqualNP.Outside.L_meta_134183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14742830381481922079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134183_aux.witness (by decide +kernel)
