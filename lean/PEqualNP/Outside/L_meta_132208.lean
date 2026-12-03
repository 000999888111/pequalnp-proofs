import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132208_aux

theorem PEqualNP.Outside.L_meta_132208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870547206748049681 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132208_aux.witness (by decide +kernel)
