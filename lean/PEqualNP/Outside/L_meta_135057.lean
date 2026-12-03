import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135057_aux

theorem PEqualNP.Outside.L_meta_135057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4634134744282480832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135057_aux.witness (by decide +kernel)
