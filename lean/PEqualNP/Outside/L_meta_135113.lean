import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135113_aux

theorem PEqualNP.Outside.L_meta_135113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872807924793673757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135113_aux.witness (by decide +kernel)
