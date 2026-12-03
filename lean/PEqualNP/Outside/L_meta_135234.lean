import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135234_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [8, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135234_aux

theorem PEqualNP.Outside.L_meta_135234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659529494404135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135234_aux.witness (by decide +kernel)
