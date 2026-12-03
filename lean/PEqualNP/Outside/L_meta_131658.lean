import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131658_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131658_aux

theorem PEqualNP.Outside.L_meta_131658 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167946908307800307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131658_aux.witness (by decide +kernel)
