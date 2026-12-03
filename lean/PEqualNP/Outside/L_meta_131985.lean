import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131985_aux

theorem PEqualNP.Outside.L_meta_131985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17360515424010960892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131985_aux.witness (by decide +kernel)
