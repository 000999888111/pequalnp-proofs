import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133998_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 12]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133998_aux

theorem PEqualNP.Outside.L_meta_133998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294098314508892923 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133998_aux.witness (by decide +kernel)
