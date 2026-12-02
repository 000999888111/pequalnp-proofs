import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_131082_aux

theorem PEqualNP.Outside.L_meta_131082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2097935655939890600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131082_aux.witness (by decide +kernel)
