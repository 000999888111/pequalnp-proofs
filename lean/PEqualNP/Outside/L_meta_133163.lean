import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [10, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133163_aux

theorem PEqualNP.Outside.L_meta_133163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16919123079531069439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133163_aux.witness (by decide +kernel)
