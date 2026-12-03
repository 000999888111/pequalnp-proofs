import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133086_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [10, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133086_aux

theorem PEqualNP.Outside.L_meta_133086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336631717090372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133086_aux.witness (by decide +kernel)
