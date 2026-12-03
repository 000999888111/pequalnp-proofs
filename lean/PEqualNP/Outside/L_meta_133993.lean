import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133993_aux

theorem PEqualNP.Outside.L_meta_133993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12253907560835239116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133993_aux.witness (by decide +kernel)
