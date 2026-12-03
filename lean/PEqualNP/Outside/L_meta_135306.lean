import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135306_aux

theorem PEqualNP.Outside.L_meta_135306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6190901104158097600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135306_aux.witness (by decide +kernel)
